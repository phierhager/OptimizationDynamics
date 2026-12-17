"""Deterministic atlas layout for the knowledge graph.

The layout is hierarchical and needs no force simulation, so it scales linearly in the number of
declarations. Modules are discs whose declarations follow a sunflower (Vogel) spiral; directories
are circle packings of their children, ordered so that strongly connected siblings are placed next
to each other. The circle packing follows Wang et al., "Visualization of large hierarchical data by
circle packing" (CHI 2006), with Welzl's algorithm for the enclosing circle, as in d3-hierarchy.
"""

from __future__ import annotations

import math
import random
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, field

GOLDEN_ANGLE = math.pi * (3 - math.sqrt(5))
SPIRAL = 0.62  # Vogel spiral scale: one declaration per unit of area, roughly
EPSILON = 1e-9


@dataclass(eq=False)
class Circle:
    """A circle with a mutable position."""

    r: float
    x: float = 0.0
    y: float = 0.0


@dataclass(eq=False)
class TreeNode:
    """A directory or module of the cluster hierarchy."""

    name: str
    parent: TreeNode | None = None
    children: list[TreeNode] = field(default_factory=list)
    weight: float = 0.0  # number of declarations (possibly emphasized) in a module leaf
    module: int = -1  # module index for leaves
    circle: Circle = field(default_factory=lambda: Circle(0.0))

    @property
    def is_leaf(self) -> bool:
        """Leaves are modules; inner nodes are directories."""
        return self.module >= 0

    def walk(self) -> Iterable[TreeNode]:
        """Pre-order traversal in child order."""
        stack = [self]
        while stack:
            node = stack.pop()
            yield node
            stack.extend(reversed(node.children))


def spiral(count: int) -> list[tuple[float, float]]:
    """Vogel's sunflower spiral: evenly spread points in a disc, densest order first."""
    return [
        (
            SPIRAL * math.sqrt(i + 0.5) * math.cos(i * GOLDEN_ANGLE),
            SPIRAL * math.sqrt(i + 0.5) * math.sin(i * GOLDEN_ANGLE),
        )
        for i in range(count)
    ]


def spiral_radius(count: float) -> float:
    """Radius of a module disc holding `count` spiral points with a small margin."""
    return SPIRAL * math.sqrt(max(count, 1.0)) + 0.9


def _place(b: Circle, a: Circle, c: Circle) -> None:
    dx, dy = b.x - a.x, b.y - a.y
    d2 = dx * dx + dy * dy
    if d2:
        a2 = (a.r + c.r) ** 2
        b2 = (b.r + c.r) ** 2
        if a2 > b2:
            x = (d2 + b2 - a2) / (2 * d2)
            y = math.sqrt(max(0.0, b2 / d2 - x * x))
            c.x, c.y = b.x - x * dx - y * dy, b.y - x * dy + y * dx
        else:
            x = (d2 + a2 - b2) / (2 * d2)
            y = math.sqrt(max(0.0, a2 / d2 - x * x))
            c.x, c.y = a.x + x * dx - y * dy, a.y + x * dy + y * dx
    else:
        c.x, c.y = a.x + c.r, a.y


def _intersects(a: Circle, b: Circle) -> bool:
    dr = a.r + b.r - 1e-6
    dx, dy = b.x - a.x, b.y - a.y
    return dr > 0 and dr * dr > dx * dx + dy * dy


@dataclass(eq=False)
class _Chain:
    circle: Circle
    next: _Chain | None = None
    previous: _Chain | None = None


def _score(node: _Chain) -> float:
    assert node.next is not None
    a, b = node.circle, node.next.circle
    ab = a.r + b.r
    dx = (a.x * b.r + b.x * a.r) / ab
    dy = (a.y * b.r + b.y * a.r) / ab
    return dx * dx + dy * dy


def _encloses_not(a: Circle, b: Circle) -> bool:
    dr = a.r - b.r
    dx, dy = b.x - a.x, b.y - a.y
    return dr < 0 or dr * dr < dx * dx + dy * dy


def _encloses_weak(a: Circle, b: Circle) -> bool:
    dr = a.r - b.r + max(a.r, b.r, 1.0) * EPSILON
    dx, dy = b.x - a.x, b.y - a.y
    return dr > 0 and dr * dr > dx * dx + dy * dy


def _encloses_weak_all(a: Circle, basis: Sequence[Circle]) -> bool:
    return all(_encloses_weak(a, b) for b in basis)


def _basis2(a: Circle, b: Circle) -> Circle:
    x21, y21, r21 = b.x - a.x, b.y - a.y, b.r - a.r
    length = math.hypot(x21, y21)
    return Circle(
        (length + a.r + b.r) / 2,
        (a.x + b.x + x21 / length * r21) / 2,
        (a.y + b.y + y21 / length * r21) / 2,
    )


def _basis3(a: Circle, b: Circle, c: Circle) -> Circle:
    x1, y1, r1 = a.x, a.y, a.r
    a2, a3 = x1 - b.x, x1 - c.x
    b2, b3 = y1 - b.y, y1 - c.y
    c2, c3 = b.r - r1, c.r - r1
    d1 = x1 * x1 + y1 * y1 - r1 * r1
    d2 = d1 - b.x * b.x - b.y * b.y + b.r * b.r
    d3 = d1 - c.x * c.x - c.y * c.y + c.r * c.r
    ab = a3 * b2 - a2 * b3
    xa = (b2 * d3 - b3 * d2) / (ab * 2) - x1
    xb = (b3 * c2 - b2 * c3) / ab
    ya = (a3 * d2 - a2 * d3) / (ab * 2) - y1
    yb = (a2 * c3 - a3 * c2) / ab
    qa = xb * xb + yb * yb - 1
    qb = 2 * (r1 + xa * xb + ya * yb)
    qc = xa * xa + ya * ya - r1 * r1
    r = -(
        (qb + math.sqrt(max(0.0, qb * qb - 4 * qa * qc))) / (2 * qa) if abs(qa) > 1e-6 else qc / qb
    )
    return Circle(r, x1 + xa + xb * r, y1 + ya + yb * r)


def _enclose_basis(basis: Sequence[Circle]) -> Circle:
    if len(basis) == 1:
        return Circle(basis[0].r, basis[0].x, basis[0].y)
    if len(basis) == 2:
        return _basis2(basis[0], basis[1])
    return _basis3(basis[0], basis[1], basis[2])


def _extend_basis(basis: list[Circle], p: Circle) -> list[Circle]:
    if _encloses_weak_all(p, basis):
        return [p]
    for b in basis:
        if _encloses_not(p, b) and _encloses_weak_all(_basis2(b, p), basis):
            return [b, p]
    for i in range(len(basis) - 1):
        for j in range(i + 1, len(basis)):
            bi, bj = basis[i], basis[j]
            if (
                _encloses_not(_basis2(bi, bj), p)
                and _encloses_not(_basis2(bi, p), bj)
                and _encloses_not(_basis2(bj, p), bi)
                and _encloses_weak_all(_basis3(bi, bj, p), basis)
            ):
                return [bi, bj, p]
    raise ValueError("Degenerate enclosing-circle basis")


def enclose(circles: Sequence[Circle], rng: random.Random) -> Circle:
    """Smallest circle enclosing the given circles (Welzl's randomized algorithm)."""
    shuffled = list(circles)
    rng.shuffle(shuffled)
    basis: list[Circle] = []
    enclosing: Circle | None = None
    i = 0
    while i < len(shuffled):
        p = shuffled[i]
        if enclosing is not None and _encloses_weak(enclosing, p):
            i += 1
        else:
            basis = _extend_basis(basis, p)
            enclosing = _enclose_basis(basis)
            i = 0
    assert enclosing is not None
    return enclosing


def pack_siblings(circles: Sequence[Circle], rng: random.Random) -> float:
    """Pack circles in the given order around the origin and return the enclosing radius."""
    n = len(circles)
    if n == 0:
        return 0.0
    a = circles[0]
    a.x = a.y = 0.0
    if n == 1:
        return a.r
    b = circles[1]
    a.x, b.x, b.y = -b.r, a.r, 0.0
    if n == 2:
        return a.r + b.r
    _place(b, a, circles[2])
    na, nb, nc = _Chain(a), _Chain(b), _Chain(circles[2])
    na.next = nc.previous = nb
    nb.next = na.previous = nc
    nc.next = nb.previous = na
    i = 3
    while i < n:
        c = circles[i]
        _place(na.circle, nb.circle, c)
        node = _Chain(c)
        j, k = nb.next, na.previous
        assert j is not None and k is not None
        sj, sk = nb.circle.r, na.circle.r
        restart = False
        while True:
            if sj <= sk:
                if _intersects(j.circle, c):
                    nb = j
                    na.next, nb.previous = nb, na
                    restart = True
                    break
                sj += j.circle.r
                assert j.next is not None
                j = j.next
            else:
                if _intersects(k.circle, c):
                    na = k
                    na.next, nb.previous = nb, na
                    restart = True
                    break
                sk += k.circle.r
                assert k.previous is not None
                k = k.previous
            if j is k.next:
                break
        if restart:
            continue
        node.previous, node.next = na, nb
        na.next = nb.previous = node
        nb = node
        best, best_score = na, _score(na)
        cursor: _Chain | None = node.next
        while cursor is not nb:
            assert cursor is not None
            if (current := _score(cursor)) < best_score:
                best, best_score = cursor, current
            cursor = cursor.next
        na = best
        assert na.next is not None
        nb = na.next
        i += 1
    front = [nb.circle]
    cursor = nb.next
    while cursor is not nb:
        assert cursor is not None
        front.append(cursor.circle)
        cursor = cursor.next
    enclosing = enclose(front, rng)
    for circle in circles:
        circle.x -= enclosing.x
        circle.y -= enclosing.y
    return enclosing.r


def affinity_order(
    children: list[TreeNode], weight: Callable[[TreeNode, TreeNode], float]
) -> list[TreeNode]:
    """Largest child first, then repeatedly the child most connected to those already placed."""
    if len(children) <= 2:
        return sorted(children, key=lambda c: (-c.circle.r, c.name))
    remaining = sorted(children, key=lambda c: (-c.circle.r, c.name))
    order = [remaining.pop(0)]
    scores = {id(child): weight(order[0], child) for child in remaining}
    while remaining:
        best = max(remaining, key=lambda c: (scores[id(c)], c.circle.r, c.name))
        remaining.remove(best)
        order.append(best)
        for child in remaining:
            scores[id(child)] += weight(best, child)
    return order


def pack_tree(
    root: TreeNode, weight: Callable[[TreeNode, TreeNode], float], seed: int = 20261217
) -> None:
    """Compute absolute circles for the whole hierarchy (children reordered in place)."""
    rng = random.Random(seed)
    post: list[TreeNode] = list(root.walk())
    for node in reversed(post):
        if node.is_leaf:
            node.circle = Circle(spiral_radius(node.weight))
            continue
        node.children = affinity_order(node.children, weight)
        area = sum(child.circle.r**2 for child in node.children)
        padding = 0.6 + 0.014 * math.sqrt(area)
        circles = [Circle(child.circle.r + padding) for child in node.children]
        radius = pack_siblings(circles, rng)
        for child, circle in zip(node.children, circles, strict=True):
            child.circle.x, child.circle.y = circle.x, circle.y
        node.circle = Circle(radius + padding)
    root.circle.x = root.circle.y = 0.0
    for node in root.walk():
        for child in node.children:
            child.circle.x += node.circle.x
            child.circle.y += node.circle.y


def oklch_hex(lightness: float, chroma: float, hue_degrees: float) -> str:
    """Convert an OKLCH colour to an sRGB hex string, reducing chroma until it is in gamut."""
    h = math.radians(hue_degrees)
    for attempt in range(24):
        c = chroma * (1 - attempt / 24)
        a, b = c * math.cos(h), c * math.sin(h)
        lp = lightness + 0.3963377774 * a + 0.2158037573 * b
        mp = lightness - 0.1055613458 * a - 0.0638541728 * b
        sp = lightness - 0.0894841775 * a - 1.2914855480 * b
        lc, mc, sc = lp**3, mp**3, sp**3
        rgb = (
            4.0767416621 * lc - 3.3077115913 * mc + 0.2309699292 * sc,
            -1.2684380046 * lc + 2.6097574011 * mc - 0.3413193965 * sc,
            -0.0041960863 * lc - 0.7034186147 * mc + 1.7076147010 * sc,
        )
        if all(-1e-4 <= value <= 1 + 1e-4 for value in rgb):
            break

    def encode(value: float) -> int:
        value = min(1.0, max(0.0, value))
        value = 12.92 * value if value <= 0.0031308 else 1.055 * value ** (1 / 2.4) - 0.055
        return round(value * 255)

    return "#" + "".join(f"{encode(value):02x}" for value in rgb)
