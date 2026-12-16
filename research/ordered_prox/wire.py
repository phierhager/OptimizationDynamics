"""A complete binary format for rational ordered-prox output with shared sites.

The ordered rational site array is side information; its SHA-256 digest is
charged in the header. Precision is regenerated from sites, partition, and
the encoded error exponent. This saves plan bits at an explicit compute cost.
The certificate and source scores are not sent in this output-only protocol.
"""

from __future__ import annotations

import hashlib
import json
import struct
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import pairwise

HEADER = struct.Struct(">4sIIBH")
MAGIC = b"ODP1"
MAX_ERROR_BITS = 256
Plan = Callable[[tuple[Q, ...], int, bool], tuple[int, ...]]


def sites_digest(positions: tuple[Q, ...]) -> bytes:
    """Hash the canonical shared rational positions, without sending them."""
    return hashlib.sha256(
        json.dumps(list(map(str, positions)), separators=(",", ":")).encode()
    ).digest()


def check_sites(positions: tuple[Q, ...]) -> None:
    """Require exact, nonempty, ordered sites."""
    if not positions or any(not isinstance(x, Q) for x in positions):
        raise ValueError("nonempty rational sites required")
    if any(a >= b for a, b in pairwise(positions)):
        raise ValueError("strict site order required")


@dataclass(frozen=True)
class Packet:
    """Parsed output indices, before exact rational reconstruction."""

    stops: tuple[int, ...]
    weights: tuple[Q, ...]
    bits: tuple[int, ...]
    indices: tuple[int, ...]
    error_bits: int
    uniform: bool
    partition_bits: int
    padding_bits: int


def pack(
    positions: tuple[Q, ...],
    stops: tuple[int, ...],
    bits: tuple[int, ...],
    indices: tuple[int, ...],
    error_bits: int,
    uniform: bool,
) -> bytes:
    """Encode header, partition, all index bits, padding, and checksum."""
    check_sites(positions)
    n, count = len(positions), len(stops)
    if type(error_bits) is not int or not 0 <= error_bits <= MAX_ERROR_BITS:
        raise ValueError("unsupported error exponent")
    if type(uniform) is not bool or not len(bits) == len(indices) == count:
        raise ValueError("invalid output arrays")
    if (n == 1 and count) or (n > 1 and (not stops or stops[-1] != n - 1)):
        raise ValueError("incomplete partition")
    if any(type(s) is not int for s in stops) or any(a >= b for a, b in pairwise((0, *stops))):
        raise ValueError("invalid partition")
    width = (n - 2).bit_length() if n > 1 else 0
    bitmap_size = max(0, n - 2)
    list_size = max(0, count - 1) * width
    use_list = list_size < bitmap_size
    flags = int(uniform) | (int(use_list) << 1)
    header = HEADER.pack(MAGIC, n, count, flags, error_bits) + sites_digest(positions)
    if use_list:
        partition = "".join(format(s, f"0{width}b") for s in stops[:-1])
    else:
        internal = set(stops[:-1])
        partition = "".join("1" if s in internal else "0" for s in range(1, n - 1))
    fields = [partition]
    for b, j in zip(bits, indices, strict=True):
        if type(b) is not int or b < 0 or type(j) is not int or not 0 <= j <= 2**b:
            raise ValueError("invalid quantizer index")
        fields.append(format(j, f"0{b + 1}b"))
    binary = "".join(fields)
    binary += "0" * (-len(binary) % 8)
    body = bytes(int(binary[i : i + 8], 2) for i in range(0, len(binary), 8))
    payload = header + body
    return payload + hashlib.sha256(payload).digest()


def unpack(raw: bytes, positions: tuple[Q, ...], plan: Plan) -> Packet:
    """Parse strictly, regenerating the precision plan with the given callback.

    The independent mathematical verifier supplies a checked plan instead of
    importing the encoder's allocation algorithm. Only this parser is shared.
    """
    check_sites(positions)
    prefix_size = HEADER.size + 32
    if len(raw) < prefix_size + 32:
        raise ValueError("truncated packet")
    payload, checksum = raw[:-32], raw[-32:]
    if hashlib.sha256(payload).digest() != checksum:
        raise ValueError("packet checksum mismatch")
    magic, n, count, flags, error_bits = HEADER.unpack(payload[: HEADER.size])
    if magic != MAGIC or n != len(positions) or flags & ~3 or error_bits > MAX_ERROR_BITS:
        raise ValueError("unsupported packet header")
    if payload[HEADER.size : prefix_size] != sites_digest(positions):
        raise ValueError("shared geometry mismatch")
    if (n == 1 and count != 0) or (n > 1 and not 1 <= count <= n - 1):
        raise ValueError("invalid partition count")
    binary = "".join(format(x, "08b") for x in payload[prefix_size:])
    cursor = 0

    def read(width: int) -> int:
        nonlocal cursor
        if width < 0 or cursor + width > len(binary):
            raise ValueError("truncated bit field")
        result = int(binary[cursor : cursor + width], 2) if width else 0
        cursor += width
        return result

    if flags & 2:
        width = (n - 2).bit_length() if n > 1 else 0
        internal = tuple(read(width) for _ in range(max(0, count - 1)))
        if any(s <= 0 or s >= n - 1 for s in internal):
            raise ValueError("invalid partition endpoint")
    else:
        internal = tuple(s for s in range(1, n - 1) if read(1))
        if len(internal) != max(0, count - 1):
            raise ValueError("partition bitmap has wrong population")
    if any(a >= b for a, b in pairwise(internal)):
        raise ValueError("unordered partition")
    stops = (*internal, n - 1) if n > 1 else ()
    starts = (0, *stops[:-1]) if count else ()
    weights = tuple(positions[b] - positions[a] for a, b in zip(starts, stops, strict=True))
    partition_bits = cursor
    uniform = bool(flags & 1)
    bits = plan(weights, error_bits, uniform)
    if len(bits) != count or any(type(b) is not int or b < 0 or b > 1024 for b in bits):
        raise ValueError("invalid regenerated precision plan")
    indices = tuple(read(b + 1) for b in bits)
    if any(j > 2**b for j, b in zip(indices, bits, strict=True)):
        raise ValueError("out-of-range quantizer index")
    padding = len(binary) - cursor
    if padding > 7 or read(padding):
        raise ValueError("noncanonical padding or trailing data")
    return Packet(stops, weights, bits, indices, error_bits, uniform, partition_bits, padding)
