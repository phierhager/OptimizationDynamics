"""Admit literal dyadic roots using square inequalities, without a root kernel.

This module imports no producer. Named Python integer operands are accounted
separately from interpreter, serialization and opaque native-kernel memory.
"""

from __future__ import annotations


def require(condition: bool, message: str) -> None:
    """Reject a certificate as soon as an admission condition fails."""
    if not condition:
        raise ValueError(message)


def natural(text: str) -> int:
    """Require canonical lowercase hexadecimal without a sign or prefix."""
    require(isinstance(text, str) and 1 <= len(text) <= 16390, "invalid hexadecimal length")
    require(all(c in "0123456789abcdef" for c in text), "invalid natural encoding")
    value = int(text, 16)
    require(format(value, "x") == text, "noncanonical natural encoding")
    return value


def verify(case: dict) -> dict:
    """Check every floor, exactness flag, branch, root count and operand receipt."""
    require(case["protocol"] == "near-square-roots-v1", "unknown root certificate")
    instance, method = case["instance"], case["method"]
    require(instance["protocol"] == "near-square-input-v1", "unknown root input")
    require(
        method
        in ("expanded-math", "expanded-gmp", "seeded-math", "seeded-gmp", "structured-residual"),
        "unknown numerical method",
    )
    items, values = instance["roots"], case["values"]
    require(1 <= len(items) <= 256 and len(items) == len(values), "incorrect root count")
    producer_bits = checker_bits = root_bits = calls = fast = fallback = tests = corrections = 0
    output_bits = trivial = 0
    for item, value in zip(items, values, strict=True):
        r, d, p = natural(item["integer"]), natural(item["remainder"]), item["bits"]
        require(type(p) is int and 0 <= p <= 32768, "invalid fractional precision")
        require(r.bit_length() <= 32769 and d <= 2 * r, "invalid integer-part certificate")
        k = natural(value["floor"])
        require(type(value["nonexact"]) is bool, "exactness must be boolean")
        observed = [r, d, 2 * r, r << p, p, 2 * p]
        checking = [r, d, 2 * r, k, p, 2 * p]
        if d == 0 or p == 0:
            require(value["witness"] == {"kind": "seed"}, "missing trivial seed certificate")
            require(k == r << p and value["nonexact"] == (d != 0), "incorrect trivial floor")
            producer_bits = max(
                producer_bits, *(v.bit_length() for v in observed), (k + int(d != 0)).bit_length()
            )
            checker_bits = max(checker_bits, *(v.bit_length() for v in checking))
            output_bits = max(output_bits, k.bit_length(), (k + int(d != 0)).bit_length())
            trivial += 1
            continue
        seed_work = method.startswith("seeded-")
        if seed_work:
            q = r * r + d
            observed.extend((r * r, q))
            root_bits, calls = max(root_bits, q.bit_length()), calls + 1
        expanded = method.startswith("expanded-")
        if not expanded:
            dt, divisor = d << p, 2 * r
            left = dt // (divisor + 1) if r else 0
            right = dt // divisor if r else 0
            span = right - left
            # The producer's zero case deliberately avoids forming dt.
            observed.extend((dt, divisor, divisor + 1, left, right, span))
            expanded = span > 1
            fallback += int(expanded)
        witness = value["witness"]
        if expanded:
            require(witness == {"kind": "expanded"}, "incorrect expanded branch")
            q, lower, successor = r * r + d, k * k, k + 1
            target, upper = q << (2 * p), successor * successor
            require(lower <= target < upper, "incorrect expanded floor")
            observed.extend((r * r, q, target, k, lower, successor, upper))
            checking.extend((r * r, q, target, lower, successor, upper))
            root_bits, calls = max(root_bits, target.bit_length()), calls + 1
        else:
            require(witness["kind"] == "residual", "incorrect residual branch")
            u = natural(witness["correction"])
            rt, target = r << p, d << (2 * p)
            twice, successor = rt + rt, u + 1
            lower, upper = u * (twice + u), successor * (twice + successor)
            require(left <= u <= right, "correction outside the rational bracket")
            require(k == rt + u and lower <= target < upper, "incorrect residual floor")
            checking.extend(
                (u, rt, target, twice, successor, twice + u, twice + successor, lower, upper)
            )
            candidate = right * (twice + right)
            expected = right - int(candidate > target)
            require(u == expected, "incorrect single-correction witness")
            observed.extend((target, twice, right, twice + right, candidate))
            if candidate > target:
                observed.extend((u, twice + u, lower))
            observed.extend((successor, twice + successor, upper, k, k + 1))
            corrections, tests, fast = max(corrections, u.bit_length()), tests + 1, fast + 1
        require(value["nonexact"] == (lower != target), "incorrect exactness flag")
        producer_bits = max(producer_bits, *(v.bit_length() for v in observed))
        checker_bits = max(checker_bits, *(v.bit_length() for v in checking))
        output_bits = max(output_bits, k.bit_length(), (k + int(value["nonexact"])).bit_length())
    expected_resources = {
        "explicit_arithmetic_bits": producer_bits,
        "root_calls": calls,
        "root_input_bits": root_bits,
        "fast_certificates": fast,
        "fallback_certificates": fallback,
        "candidate_tests": tests,
        "correction_bits": corrections,
        "trivial_certificates": trivial,
    }
    require(case["resources"] == expected_resources, "incorrect producer arithmetic receipt")
    return {
        **expected_resources,
        "checker_arithmetic_bits": checker_bits,
        "combined_arithmetic_bits": max(producer_bits, checker_bits),
        "literal_output_bits": output_bits,
        "certified_roots": len(items),
    }
