"""Numerical wrappers for already certified common-radical quota prices.

The established algebraic solver is unchanged. One admitted scalar supplies
all literal price intervals. A classical rational near-square enclosure is
a separate control; failed enclosure tests retain the dyadic fallback.
"""

from __future__ import annotations

from fractions import Fraction as Q

from gaussian_oracle import solve as algebraic_solve
from root_evaluation import RootBook

METHODS = ("expanded-python", "expanded-gmp", "arithmetic-gmp", "rational-auto")


def solve(instance: dict, epsilon: Q, method: str, frame: str = "primitive") -> dict:
    """Reuse the algebraic certificate and charge scalar discovery and literal output."""
    if epsilon <= 0 or method not in METHODS or frame not in ("primitive", "oriented"):
        raise ValueError("positive tolerance and supported scalar/frame policies required")
    base = algebraic_solve(instance, epsilon, frame, "algebraic")
    coefficients = []
    previous = -1
    for row in base["profiles"]:
        coefficients.extend([row["coefficient"]] * (row["up_to"] - previous))
        previous = row["up_to"]
    maximum, denominator = max(coefficients), base["price_denominator"]
    radical = base["radical"]
    words = max(radical.bit_length(), maximum.bit_length(), denominator.bit_length())

    def note(*values: int) -> None:
        nonlocal words
        words = max(words, *(abs(v).bit_length() for v in values))

    book, rational_test = None, 0
    width_numerator, width_denominator = 0, 1
    lower = upper = Q()
    scalar = {"kind": "zero"}
    if maximum:
        backend = "arithmetic-gmp" if method == "rational-auto" else method
        book = RootBook([(0, 0)], base["recognition"]["divisor"], radical, backend)
        integer, nonexact = book.value(1, 0, radical)
        remainder = book.remainders[1, radical]
        note(integer, remainder)
        accepted = False
        if method == "rational-auto" and nonexact:
            rational_test = 1
            twice, successor = 2 * integer, 2 * integer + 1
            requested = maximum * remainder * epsilon.denominator
            available = epsilon.numerator * denominator * twice * successor
            note(twice, successor, requested, available)
            accepted = integer > 0 and requested <= available
        if not nonexact:
            lower = upper = Q(integer)
            scalar = {"kind": "exact"}
        elif accepted:
            # c=s²+d: these numerators avoid forming s² again.
            twice_radical = 2 * radical
            lo, hi = twice_radical + integer - remainder, twice_radical - remainder
            lower, upper = Q(lo, successor), Q(hi, twice)
            width_numerator, width_denominator = remainder, twice * successor
            note(twice_radical, lo, hi, width_denominator)
            scalar = {"kind": "rational"}
        else:
            ratio = Q(maximum, denominator) / epsilon
            note(ratio.numerator, ratio.denominator)
            bits = max(0, ratio.numerator.bit_length() - ratio.denominator.bit_length())
            threshold = ratio.denominator << bits
            note(threshold)
            if threshold < ratio.numerator:
                bits += 1
            if bits > 16384:
                raise ValueError("shared scalar output exceeds its 16384-bit cap")
            floor, error = book.value(1, bits, radical)
            grid = 1 << bits
            lower, upper = Q(floor, grid), Q(floor + int(error), grid)
            width_numerator, width_denominator = int(error), grid
            note(floor, floor + int(error), grid)
            scalar = {"kind": "dyadic", "fractional_bits": bits}
    low_denominator, high_denominator = (
        denominator * lower.denominator,
        denominator * upper.denominator,
    )
    note(low_denominator, high_denominator)
    profiles = []
    numerators, denominators = [], []
    for quota, coefficient in enumerate(coefficients):
        lo, hi = coefficient * lower.numerator, coefficient * upper.numerator
        note(lo, hi)
        left, right = Q(lo, low_denominator), Q(hi, high_denominator)
        numerators.extend((abs(left.numerator).bit_length(), abs(right.numerator).bit_length()))
        denominators.extend((left.denominator.bit_length(), right.denominator.bit_length()))
        profiles.append({"quota": quota, "lower": str(left), "upper": str(right)})
    width_top, width_bottom = maximum * width_numerator, denominator * width_denominator
    note(width_top, width_bottom)
    return {
        "protocol": "shared-scalar-selection-v1",
        "method": method,
        "algebraic": base,
        "scalar": scalar,
        "root_receipts": [] if book is None else book.receipts(),
        "profiles": profiles,
        "resources": {
            "root_provider": None if book is None else book.resources(),
            "scalar_operand_bits": words,
            "rational_tests": rational_test,
            "rational_accepted": int(scalar["kind"] == "rational"),
            "output_numerator_bits": max(numerators),
            "output_denominator_bits": max(denominators),
            "max_interval_width": str(Q(width_top, width_bottom)),
        },
    }
