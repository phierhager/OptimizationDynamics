"""Cached geometric root witnesses for path selection and numerical output.

Near-square seeds come from coordinate differences and already checked square
norm factors. Every fallback and literal numerator is charged.
The separate verifier imports no producer code.
"""

from __future__ import annotations

import math

METHODS = (
    "expanded-python",
    "expanded-gmp",
    "geometric-python",
    "geometric-gmp",
    "arithmetic-python",
    "arithmetic-gmp",
)


class RootBook:
    """Reuse exact root enclosures across classification, decisions and output."""

    def __init__(self, vertices: list, divisor: list, metric: int, method: str) -> None:
        """Index normalized norm classes; defer physical coordinate construction."""
        if (
            method not in METHODS
            or len(divisor) != 2
            or type(metric) is not int
            or metric <= 0
            or sum(x * x for x in divisor) != metric
        ):
            raise ValueError("invalid geometric root backend")
        self.method, self.metric, self.divisor = method, metric, tuple(divisor)
        self.vectors = {0: (0, 0), 1: (1, 0)}
        self.descriptors, self.cache, self.records, self.remainders = {}, {}, {}, {}
        self.words = max(metric.bit_length(), *(abs(x).bit_length() for x in divisor))
        self.input_bits = self.input_bit_total = self.kernels = self.fallbacks = 0
        self.factor_seeds = 0
        self.counts = dict.fromkeys(
            ("seed", "exact", "residual", "factor_residual", "expanded", "product"), 0
        )
        for i, a in enumerate(vertices):
            for b in vertices[i + 1 :]:
                dx, dy = a[0] - b[0], a[1] - b[1]
                q = dx * dx + dy * dy
                self.note(dx, dy, q)
                self.vectors.setdefault(q, (dx, dy))

    def note(self, *values: int) -> None:
        """Observe named arithmetic operands, excluding opaque kernel internals."""
        self.words = max(self.words, *(abs(v).bit_length() for v in values))

    def descriptor(self, square: int, metric: int) -> tuple:
        """Derive an integer-part candidate from the verified physical coordinates."""
        key = square, metric
        if key not in self.descriptors:
            if square not in self.vectors or metric not in (1, self.metric):
                raise ValueError("unknown geometric norm or metric")
            dx, dy = self.vectors[square]
            if metric != 1:
                a, b = self.divisor
                dx, dy = a * dx - b * dy, a * dy + b * dx
            r, d = max(abs(dx), abs(dy)), min(abs(dx), abs(dy)) ** 2
            physical = square * metric
            self.note(dx, dy, physical, r, d, 2 * r)
            self.descriptors[key] = physical, r, d
        return self.descriptors[key]

    def known(self, square: int, bits: int, metric: int = 1) -> bool:
        """Identify literal matrix/output reuse without adding another root record."""
        return square == 0 or (square, metric, bits) in self.cache

    def value(self, square: int, bits: int, metric: int = 1) -> tuple:
        """Return the floor and its nonexact flag; cache by norm, metric and precision."""
        if type(bits) is not int or not 0 <= bits <= 16384:
            raise ValueError("invalid root precision")
        if square == 0:
            return 0, False
        key = square, metric, bits
        if key in self.cache:
            return self.cache[key]
        q, r, d = self.descriptor(square, metric)
        self.note(bits, 2 * bits)
        record = {"square": square, "physical": metric != 1, "bits": bits}
        zero = self.cache.get((square, metric, 0))
        scale = self.cache.get((1, metric, 0)) if metric != 1 else None
        normalized = (1, False) if square == 1 else self.cache.get((square, 1, 0))
        product = None
        if scale is not None and normalized is not None and not normalized[1]:
            k, s = normalized[0], scale[0]
            remainder = self.remainders[1, metric]
            # Exact products and zero-bit outputs are shared by all controls.
            if self.method.startswith("arithmetic-") or remainder == 0 or bits == 0:
                noise = k * remainder
                budget = noise << bits
                self.note(k, s, remainder, noise, budget, 2 * s)
                if budget <= 2 * s:
                    product = k * s << bits
                    self.note(product)
        factor_seed = (
            product is None
            and self.method.startswith("arithmetic-")
            and scale is not None
            and normalized is not None
            and not normalized[1]
            and noise <= 2 * s
        )
        if factor_seed:
            factor_r, factor_d = k * s, k * k * remainder
            self.note(factor_r, k * k, factor_d, 2 * factor_r)
            factor_seed = (r, d) != (factor_r, factor_d)
            if factor_seed:
                r, d = factor_r, factor_d
                self.factor_seeds += 1
        seed = d <= 2 * r
        if product is not None:
            floor, error = product, remainder != 0
            record["kind"] = "product"
        elif seed and (d == 0 or bits == 0):
            floor, error = r << bits, d != 0
            record["kind"] = "seed"
            self.note(floor)
        elif bits > 0 and zero is not None and not zero[1]:
            floor, error = zero[0] << bits, False
            record["kind"] = "exact"
            self.note(floor)
        else:
            filtered = not self.method.startswith("expanded-")
            residual = filtered and seed
            if residual:
                dt, divisor = d << bits, 2 * r
                successor = divisor + 1
                lower, upper = dt // successor, dt // divisor
                width = upper - lower
                self.note(dt, divisor, successor, lower, upper, width)
                residual = width <= 1
            if residual:
                rt, target = r << bits, d << (2 * bits)
                twice = 2 * rt
                u = upper
                factor = twice + u
                product = u * factor
                self.note(rt, target, twice, u, factor, product)
                if product > target:
                    u -= 1
                    factor = twice + u
                    product = u * factor
                    self.note(u, factor, product)
                floor, error = rt + u, product != target
                self.note(floor)
                record.update(kind="factor_residual" if factor_seed else "residual", correction=u)
            else:
                target = q << (2 * bits)
                self.note(target)
                self.input_bits = max(self.input_bits, target.bit_length())
                self.input_bit_total += target.bit_length()
                self.kernels += 1
                self.fallbacks += int(filtered)
                if self.method.endswith("-gmp"):
                    import gmpy2  # noqa: PLC0415 — native dependency is loaded only when used.

                    floor = int(gmpy2.isqrt(target))
                else:
                    floor = math.isqrt(target)
                product = floor * floor
                error = product != target
                self.note(floor, product)
                record.update(kind="expanded", floor=floor)
        self.counts[record["kind"]] += 1
        if bits == 0:
            remainder = d if record["kind"] == "seed" else q - floor * floor
            self.note(remainder)
            self.remainders[square, metric] = remainder
        self.records[key] = record
        self.cache[key] = floor, error
        return self.cache[key]

    def nonexact(self, square: int, bits: int) -> bool:
        """Supply signed-cover error flags from the already cached normalized roots."""
        return self.value(square, bits)[1]

    def receipts(self) -> list:
        """Serialize each cached root witness once in canonical order."""
        return [self.records[key] for key in sorted(self.records)]

    def resources(self) -> dict:
        """Separate actual kernel calls, named operands and proof-record counts."""
        return {
            "root_records": len(self.records),
            "root_kernel_calls": self.kernels,
            "root_kernel_input_bits": self.input_bits,
            "root_kernel_input_bit_total": self.input_bit_total,
            "root_operand_bits": self.words,
            "root_fallbacks": self.fallbacks,
            "root_factor_seed_uses": self.factor_seeds,
            **{f"root_{kind}_records": n for kind, n in self.counts.items()},
        }
