"""Rootless admission of cached path/output root witnesses.

No producer is imported. Expanded witnesses use square inequalities; residual
witnesses use recentered inequalities; square-norm transfers use a checked
integer coefficient and shared scale remainder.
"""

from __future__ import annotations

from verify_precision import require

METHODS = {
    "expanded-python",
    "expanded-gmp",
    "geometric-python",
    "geometric-gmp",
    "arithmetic-python",
    "arithmetic-gmp",
}


class CheckRootBook:
    """Validate every numerical witness before binding it to path costs."""

    def __init__(
        self, vertices: list, divisor: list, metric: int, method: str, records: list
    ) -> None:
        """Build independent norm descriptors and admit a canonical witness list."""
        require(method in METHODS, "unknown root backend")
        require(
            len(divisor) == 2 and sum(v * v for v in divisor) == metric > 0, "invalid metric factor"
        )
        self.factor, self.metric, self.method = tuple(divisor), metric, method
        self.vectors = {0: (0, 0), 1: (1, 0)}
        self.values, self.descriptors, self.remainders, self.used = {}, {}, {}, set()
        self.words = self.checked_words = max(
            metric.bit_length(), *(abs(v).bit_length() for v in divisor)
        )
        self.kernels = self.kernel_bits = self.kernel_bit_total = self.fallbacks = 0
        self.factor_seeds = 0
        self.counts = dict.fromkeys(
            ("seed", "exact", "residual", "factor_residual", "expanded", "product"), 0
        )
        for i in range(len(vertices)):
            for j in range(i + 1, len(vertices)):
                x = vertices[i][0] - vertices[j][0]
                y = vertices[i][1] - vertices[j][1]
                q = x * x + y * y
                self.observe(x, y, q)
                if q not in self.vectors:
                    self.vectors[q] = x, y
        keys = []
        for record in records:
            q, p, physical = record["square"], record["bits"], record["physical"]
            require(type(q) is int and q > 0 and q in self.vectors, "unknown root norm")
            require(type(p) is int and 0 <= p <= 16384, "invalid root precision")
            require(
                type(physical) is bool and (not physical or metric != 1), "invalid root metric tag"
            )
            keys.append((q, physical, p))
        require(keys == sorted(set(keys)), "noncanonical or duplicate root witnesses")
        for key, record in zip(keys, records, strict=True):
            self.admit(key, record)

    def observe(self, *values: int) -> None:
        """Account for recreated producer operands and actual checker work."""
        maximum = max(abs(v).bit_length() for v in values)
        self.words = max(self.words, maximum)
        self.checked_words = max(self.checked_words, maximum)

    def check_operands(self, *values: int) -> None:
        """Record additional inequalities formed only by independent admission."""
        self.checked_words = max(self.checked_words, *(abs(v).bit_length() for v in values))

    def descriptor(self, q: int, physical: bool) -> tuple:
        """Rebuild physical differences from the independently verified multiplier."""
        key = q, physical
        if key not in self.descriptors:
            x, y = self.vectors[q]
            if physical:
                real, imag = self.factor
                x, y = real * x - imag * y, imag * x + real * y
            r = max(abs(x), abs(y))
            d = min(abs(x), abs(y)) ** 2
            target = q * (self.metric if physical else 1)
            self.observe(x, y, target, r, d, 2 * r)
            self.descriptors[key] = target, r, d
        return self.descriptors[key]

    def admit(self, key: tuple, record: dict) -> None:
        """Check the exact floor and the claimed deterministic backend branch."""
        q, physical, p = key
        target, r, d = self.descriptor(q, physical)
        self.observe(p, 2 * p)
        previous = self.values.get((q, physical, 0))
        scale = self.values.get((1, True, 0)) if physical else None
        normalized = (1, False) if q == 1 else self.values.get((q, False, 0))
        product = None
        if scale is not None and normalized is not None and not normalized[1]:
            coefficient, base = normalized[0], scale[0]
            remainder = self.remainders[1, True]
            if self.method.startswith("arithmetic-") or remainder == 0 or p == 0:
                noise = coefficient * remainder
                budget = noise << p
                self.observe(coefficient, base, remainder, noise, budget, 2 * base)
                if budget <= 2 * base:
                    product = coefficient * base << p
                    self.observe(product)
        factor_seed = (
            product is None
            and self.method.startswith("arithmetic-")
            and scale is not None
            and normalized is not None
            and not normalized[1]
            and noise <= 2 * base
        )
        if factor_seed:
            factor_r, factor_d = coefficient * base, coefficient * coefficient * remainder
            self.observe(factor_r, coefficient * coefficient, factor_d, 2 * factor_r)
            factor_seed = (r, d) != (factor_r, factor_d)
            if factor_seed:
                r, d = factor_r, factor_d
                self.factor_seeds += 1
        seed = d <= 2 * r
        payload = set()
        if product is not None:
            expected_kind, floor, error = "product", product, remainder != 0
        elif seed and (d == 0 or p == 0):
            expected_kind, floor, error = "seed", r << p, d != 0
            self.observe(floor)
        elif p > 0 and previous is not None and not previous[1]:
            expected_kind, floor, error = "exact", previous[0] << p, False
            self.observe(floor)
        else:
            filtered = not self.method.startswith("expanded-")
            residual = filtered and seed
            if residual:
                dt, divisor = d << p, 2 * r
                successor = divisor + 1
                lo, hi = dt // successor, dt // divisor
                width = hi - lo
                self.observe(dt, divisor, successor, lo, hi, width)
                residual = width <= 1
            if residual:
                expected_kind = "factor_residual" if factor_seed else "residual"
                payload = {"correction"}
                require(
                    record.get("kind") == expected_kind and "correction" in record,
                    "missing residual witness",
                )
                u = record["correction"]
                require(type(u) is int and u >= 0, "invalid residual correction")
                rt, rhs = r << p, d << (2 * p)
                twice = 2 * rt
                candidate_factor = twice + hi
                candidate = hi * candidate_factor
                self.observe(rt, rhs, twice, hi, candidate_factor, candidate)
                expected = hi - int(candidate > rhs)
                require(lo <= u <= hi and u == expected, "incorrect single-correction branch")
                left = u * (twice + u)
                right = (u + 1) * (twice + u + 1)
                require(left <= rhs < right, "invalid recentered root certificate")
                if candidate > rhs:
                    self.observe(u, twice + u, left)
                floor, error = rt + u, left != rhs
                self.observe(floor)
                self.check_operands(u, u + 1, twice + u, twice + u + 1, left, right)
            else:
                expected_kind, payload = "expanded", {"floor"}
                require(
                    record.get("kind") == "expanded" and "floor" in record,
                    "missing expanded witness",
                )
                floor = record["floor"]
                require(type(floor) is int and floor >= 0, "invalid expanded root")
                scaled = target << (2 * p)
                lower, upper = floor * floor, (floor + 1) * (floor + 1)
                require(lower <= scaled < upper, "incorrect expanded root bounds")
                error = lower != scaled
                self.observe(scaled, floor, lower)
                self.check_operands(floor + 1, upper)
                self.kernels += 1
                self.kernel_bits = max(self.kernel_bits, scaled.bit_length())
                self.kernel_bit_total += scaled.bit_length()
                self.fallbacks += int(filtered)
        require(record["kind"] == expected_kind, "incorrect root witness kind")
        require(
            set(record) == {"square", "physical", "bits", "kind"} | payload,
            "unexpected root payload",
        )
        self.counts[expected_kind] += 1
        if p == 0:
            remainder = d if expected_kind == "seed" else target - floor * floor
            self.observe(remainder)
            self.remainders[q, physical] = remainder
        self.values[key] = floor, error

    def known(self, square: int, bits: int, metric: int = 1) -> bool:
        """Identify prior-precision availability when reproducing the output schedule."""
        # Canonical certificates contain every future record already; the outer
        # checker derives matrix reuse from the independently reconstructed stage.
        return square == 0 or (square, metric != 1, bits) in self.used

    def value(self, square: int, bits: int, metric: int = 1) -> tuple:
        """Bind one required root to an already admitted cached enclosure."""
        require(metric in (1, self.metric), "unknown queried metric")
        if square == 0:
            return 0, False
        key = square, metric != 1, bits
        require(key in self.values, "missing root witness")
        self.used.add(key)
        return self.values[key]

    def nonexact(self, square: int, bits: int) -> bool:
        """Supply signed-cover errors from independently admitted normalized roots."""
        return self.value(square, bits)[1]

    def resources(self) -> dict:
        """Reconstruct producer accounting from every admitted arithmetic branch."""
        return {
            "root_records": len(self.values),
            "root_kernel_calls": self.kernels,
            "root_kernel_input_bits": self.kernel_bits,
            "root_kernel_input_bit_total": self.kernel_bit_total,
            "root_operand_bits": self.words,
            "root_fallbacks": self.fallbacks,
            "root_factor_seed_uses": self.factor_seeds,
            **{f"root_{kind}_records": n for kind, n in self.counts.items()},
        }

    def finish(self) -> dict:
        """Reject unused receipts and report additional actual verification operands."""
        require(self.used == set(self.values), "unused root witnesses")
        return {
            "verification_root_kernel_calls": 0,
            "verification_root_operand_bits": self.checked_words,
            "root_witnesses_checked": len(self.values),
        }
