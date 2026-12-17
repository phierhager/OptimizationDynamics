"""Independent admission of one-scalar numerical quota certificates.

No producer or root kernel is imported. The existing independent algebraic
checker supplies exact coefficients and scale; root receipts and rational
enclosures supply literal numerical intervals at the requested accuracy.
"""

from __future__ import annotations

from fractions import Fraction as Q

from verify_gaussian import same
from verify_gaussian import verify_any as verify_algebraic
from verify_precision import require
from verify_root_evaluation import CheckRootBook

METHODS = {"expanded-python", "expanded-gmp", "arithmetic-gmp", "rational-auto"}


def verify(case: dict) -> dict:
    """Admit the algebraic optimum, scalar branch, all literal prices and counters."""
    require(case["protocol"] == "shared-scalar-selection-v1", "unknown shared scalar protocol")
    method, base = case["method"], case["algebraic"]
    require(method in METHODS, "unknown scalar evaluation method")
    require(
        base["protocol"] == "gaussian-quota-v1"
        and base["route"] == "exact"
        and base["output"] == "algebraic",
        "missing exact algebraic quota certificate",
    )
    algebraic = verify_algebraic(base)
    require(algebraic["exact_selection"], "algebraic selection is not exact")
    epsilon = Q(base["epsilon"])
    require(epsilon > 0, "nonpositive numerical tolerance")
    rows = base["profiles"]
    n = len(base["instance"]["points"])
    require(
        [r["up_to"] for r in rows] == sorted({r["up_to"] for r in rows}) and rows[-1]["up_to"] == n,
        "algebraic quota ranges are incomplete",
    )
    coefficients = [next(r["coefficient"] for r in rows if r["up_to"] >= q) for q in range(n + 1)]
    maximum, scale, c = max(coefficients), base["price_denominator"], base["radical"]
    words = max(c.bit_length(), maximum.bit_length(), scale.bit_length())

    def observe(*values: int) -> None:
        nonlocal words
        words = max(words, *(abs(v).bit_length() for v in values))

    book, tested, accepted = None, 0, False
    extra_words = 0
    left = right = Q(0)
    width_top, width_bottom = 0, 1
    scalar = {"kind": "zero"}
    if maximum:
        backend = "arithmetic-gmp" if method == "rational-auto" else method
        book = CheckRootBook(
            [(0, 0)], base["recognition"]["divisor"], c, backend, case["root_receipts"]
        )
        floor, error = book.value(1, 0, c)
        physical = c != 1
        delta = book.remainders[1, physical]
        observe(floor, delta)
        require(0 <= delta <= 2 * floor, "invalid unscaled scalar remainder")
        if method == "rational-auto" and error:
            tested = 1
            twice, successor = 2 * floor, 2 * floor + 1
            demand = maximum * delta * epsilon.denominator
            budget = epsilon.numerator * scale * twice * successor
            observe(twice, successor, demand, budget)
            accepted = floor > 0 and demand <= budget
        if not error:
            left = right = Q(floor)
            scalar = {"kind": "exact"}
        elif accepted:
            # The checked decomposition c=floor²+delta and the seed bound
            # imply these classical secant/tangent square-root enclosures.
            twice_c = 2 * c
            numerator_left, numerator_right = twice_c + floor - delta, twice_c - delta
            left, right = Q(numerator_left, successor), Q(numerator_right, twice)
            width_top, width_bottom = delta, twice * successor
            observe(twice_c, numerator_left, numerator_right, width_bottom)
            scalar = {"kind": "rational"}
        else:
            # Verify minimality of the supplied exponent directly, without
            # repeating one rational comparison for every requested bit.
            p = case["scalar"].get("fractional_bits")
            require(type(p) is int and 0 <= p <= 16384, "invalid scalar precision")
            ratio = Q(maximum, scale) / epsilon
            budget = ratio.denominator << p
            require(ratio.numerator <= budget, "insufficient shared scalar precision")
            require(
                p == 0 or (ratio.denominator << (p - 1)) < ratio.numerator,
                "shared scalar precision is not minimal",
            )
            extra_words = budget.bit_length()
            # The remaining estimate is resource reconstruction, rather
            # than the mathematical admission of the exponent.
            estimate = max(0, ratio.numerator.bit_length() - ratio.denominator.bit_length())
            observe(ratio.numerator, ratio.denominator, ratio.denominator << estimate)
            value, nonexact = book.value(1, p, c)
            unit = 1 << p
            left, right = Q(value, unit), Q(value + int(nonexact), unit)
            width_top, width_bottom = int(nonexact), unit
            observe(value, value + int(nonexact), unit)
            scalar = {"kind": "dyadic", "fractional_bits": p}
    else:
        same(case["root_receipts"], [], "zero prices carried unused roots")
    same(case["scalar"], scalar, "incorrect scalar branch or precision")
    left_denominator, right_denominator = scale * left.denominator, scale * right.denominator
    observe(left_denominator, right_denominator)
    expected, numerator_bits, denominator_bits = [], [], []
    for quota, k in enumerate(coefficients):
        low, high = k * left.numerator, k * right.numerator
        observe(low, high)
        a, b = Q(low, left_denominator), Q(high, right_denominator)
        expected.append({"quota": quota, "lower": str(a), "upper": str(b)})
        numerator_bits.extend((abs(a.numerator).bit_length(), abs(b.numerator).bit_length()))
        denominator_bits.extend((a.denominator.bit_length(), b.denominator.bit_length()))
    same(case["profiles"], expected, "incorrect literal quota prices")
    final_numerator, final_denominator = maximum * width_top, scale * width_bottom
    observe(final_numerator, final_denominator)
    width = Q(final_numerator, final_denominator)
    require(width <= epsilon, "shared interval is too wide")
    resources = {
        "root_provider": None if book is None else book.resources(),
        "scalar_operand_bits": words,
        "rational_tests": tested,
        "rational_accepted": int(accepted),
        "output_numerator_bits": max(numerator_bits),
        "output_denominator_bits": max(denominator_bits),
        "max_interval_width": str(width),
    }
    same(case["resources"], resources, "incorrect scalar work or output counters")
    return {
        **resources,
        "algebraic": algebraic,
        "root_verification": None if book is None else book.finish(),
        "scalar_verification_operand_bits": max(words, extra_words),
        "quotas_certified": len(coefficients),
        "exact_selection_quotas": len(coefficients),
    }
