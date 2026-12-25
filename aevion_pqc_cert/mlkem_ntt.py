"""Exact FIPS 203 ML-KEM arithmetic, NTT, INTT, and base-case multiplication.

Claim ceiling: FIPS203_MLKEM_RING_AND_NTT_EXACT_MODEL.
This is a local executable model check, not a FIPS validation certificate.
"""

from __future__ import annotations

import hashlib
import random
from typing import Any

Q = 3329
N = 256
ZETA = 17
INV128 = 3303
ZETA_ORDER = 256
SCHEMA = "aevion.pqc_certificate.v1"
CLAIM_CEILING = "FIPS203_MLKEM_RING_AND_NTT_EXACT_MODEL"
AUTHORITY = "NONE"
PROMOTION = "HOLD"

PARAM_SETS: dict[str, dict[str, int]] = {
    "ML-KEM-512": {"k": 2, "eta1": 3, "eta2": 2, "du": 10, "dv": 4},
    "ML-KEM-768": {"k": 3, "eta1": 2, "eta2": 2, "du": 10, "dv": 4},
    "ML-KEM-1024": {"k": 4, "eta1": 2, "eta2": 2, "du": 11, "dv": 5},
}


class MlKemError(ValueError):
    """Fail-closed arithmetic or parameter error."""


def _require_nat(value: Any, label: str) -> int:
    if not isinstance(value, int) or isinstance(value, bool):
        raise MlKemError(f"{label} must be an integer")
    return value


def _require_mod(value: Any, label: str, modulus: int = Q) -> int:
    number = _require_nat(value, label)
    if number < 0 or number >= modulus:
        raise MlKemError(f"{label} must be in [0, {modulus - 1}]")
    return number


def is_prime(value: int) -> bool:
    number = _require_nat(value, "value")
    if number < 2:
        return False
    if number % 2 == 0:
        return number == 2
    divisor = 3
    while divisor * divisor <= number:
        if number % divisor == 0:
            return False
        divisor += 2
    return True


def bit_reverse_7(value: int) -> int:
    number = _require_nat(value, "bit_reverse_7 input")
    if number < 0 or number > 127:
        raise MlKemError("bit_reverse_7 input must be in [0, 127]")
    result = 0
    remaining = number
    for _ in range(7):
        result = (result << 1) | (remaining & 1)
        remaining >>= 1
    return result


def compute_zetas(zeta: int = ZETA, modulus: int = Q) -> list[int]:
    zeta_value = _require_mod(zeta, "zeta", modulus)
    if not is_prime(modulus):
        raise MlKemError("modulus must be prime")
    return [pow(zeta_value, bit_reverse_7(index), modulus) for index in range(128)]


ZETAS = compute_zetas()


def verify_zeta_order(zeta: int = ZETA, modulus: int = Q, order: int = ZETA_ORDER) -> dict[str, Any]:
    zeta_value = _require_mod(zeta, "zeta", modulus)
    order_value = _require_nat(order, "order")
    if order_value != 256:
        raise MlKemError("only the 256th-root order is supported")
    powers_equal_one = [exponent for exponent in range(1, 257) if pow(zeta_value, exponent, modulus) == 1]
    checks = {
        "q": modulus,
        "q_prime": is_prime(modulus),
        "n": N,
        "zeta": zeta_value,
        "power_128": pow(zeta_value, 128, modulus),
        "power_128_equals_minus_one": pow(zeta_value, 128, modulus) == modulus - 1,
        "power_256": pow(zeta_value, 256, modulus),
        "power_256_equals_one": pow(zeta_value, 256, modulus) == 1,
        "smallest_positive_order": powers_equal_one[0] if powers_equal_one else None,
        "order_exactly_256": powers_equal_one == [256],
        "inv128": INV128,
        "inv128_product_mod_q": (128 * INV128) % modulus,
        "inv128_ok": (128 * INV128) % modulus == 1,
    }
    ok = (
        checks["q_prime"]
        and checks["power_128_equals_minus_one"]
        and checks["power_256_equals_one"]
        and checks["order_exactly_256"]
        and checks["inv128_ok"]
    )
    checks["ok"] = bool(ok)
    if not ok:
        raise MlKemError(f"zeta/arithmetic verification failed: {checks}")
    return checks


def validate_poly(poly: Any, label: str = "polynomial") -> list[int]:
    if not isinstance(poly, list) or len(poly) != N:
        raise MlKemError(f"{label} must be a list of {N} coefficients")
    result: list[int] = []
    for index, coefficient in enumerate(poly):
        result.append(_require_mod(coefficient, f"{label}[{index}]"))
    return result


def add_mod(left: int, right: int) -> int:
    return (_require_mod(left, "add left") + _require_mod(right, "add right")) % Q


def sub_mod(left: int, right: int) -> int:
    return (_require_mod(left, "sub left") - _require_mod(right, "sub right")) % Q


def mul_mod(left: int, right: int) -> int:
    return (_require_mod(left, "mul left") * _require_mod(right, "mul right")) % Q


def ntt(poly: list[int]) -> list[int]:
    values = validate_poly(poly)
    index = 1
    length = 128
    while length >= 2:
        for start in range(0, N, 2 * length):
            zeta_value = ZETAS[index]
            index += 1
            for offset in range(start, start + length):
                product = mul_mod(zeta_value, values[offset + length])
                values[offset + length] = sub_mod(values[offset], product)
                values[offset] = add_mod(values[offset], product)
        length //= 2
    return values


def intt(poly: list[int]) -> list[int]:
    values = validate_poly(poly)
    index = 127
    length = 2
    while length <= 128:
        for start in range(0, N, 2 * length):
            zeta_value = ZETAS[index]
            index -= 1
            for offset in range(start, start + length):
                original = values[offset]
                values[offset] = add_mod(original, values[offset + length])
                values[offset + length] = mul_mod(
                    zeta_value,
                    sub_mod(values[offset + length], original),
                )
        length *= 2
    return [mul_mod(value, INV128) for value in values]


def gamma_for_pair(index: int) -> int:
    pair_index = _require_nat(index, "pair index")
    if pair_index < 0 or pair_index > 127:
        raise MlKemError("pair index must be in [0, 127]")
    return pow(ZETA, 2 * bit_reverse_7(pair_index) + 1, Q)


def base_case_multiply(
    a0: int,
    a1: int,
    b0: int,
    b1: int,
    gamma: int,
) -> tuple[int, int]:
    left0 = _require_mod(a0, "a0")
    left1 = _require_mod(a1, "a1")
    right0 = _require_mod(b0, "b0")
    right1 = _require_mod(b1, "b1")
    gamma_value = _require_mod(gamma, "gamma")
    out0 = (mul_mod(left0, right0) + mul_mod(mul_mod(left1, right1), gamma_value)) % Q
    out1 = (mul_mod(left0, right1) + mul_mod(left1, right0)) % Q
    return out0, out1


def multiply_ntts(left: list[int], right: list[int]) -> list[int]:
    left_values = validate_poly(left, "left NTT")
    right_values = validate_poly(right, "right NTT")
    result = [0] * N
    for index in range(128):
        gamma = gamma_for_pair(index)
        out0, out1 = base_case_multiply(
            left_values[2 * index],
            left_values[2 * index + 1],
            right_values[2 * index],
            right_values[2 * index + 1],
            gamma,
        )
        result[2 * index] = out0
        result[2 * index + 1] = out1
    return result


def negacyclic_convolution(left: list[int], right: list[int]) -> list[int]:
    left_values = validate_poly(left, "left polynomial")
    right_values = validate_poly(right, "right polynomial")
    result = [0] * N
    for left_index, left_value in enumerate(left_values):
        if left_value == 0:
            continue
        for right_index, right_value in enumerate(right_values):
            if right_value == 0:
                continue
            position = left_index + right_index
            product = left_value * right_value
            if position < N:
                result[position] = (result[position] + product) % Q
            else:
                result[position - N] = (result[position - N] - product) % Q
    return result


def deterministic_vectors() -> list[dict[str, Any]]:
    vectors: list[dict[str, Any]] = []
    vectors.append(
        {
            "name": "delta_basis",
            "left": [1] + [0] * (N - 1),
            "right": [0, 1] + [0] * (N - 2),
        }
    )
    vectors.append(
        {
            "name": "boundary_coefficients",
            "left": [Q - 1] * N,
            "right": [0] * (N - 1) + [Q - 1],
        }
    )
    variants = [
        ("deterministic_prng_a", 0xA3E10F),
        ("deterministic_prng_b", 0x5EED2026),
        ("deterministic_prng_c", 0x1234ABCD),
    ]
    for name, seed in variants:
        generator = random.Random(seed)
        vectors.append(
            {
                "name": name,
                "left": [generator.randrange(Q) for _ in range(N)],
                "right": [generator.randrange(Q) for _ in range(N)],
            }
        )
    return vectors


def validate_param_set(name: str) -> dict[str, Any]:
    if not isinstance(name, str):
        raise MlKemError("parameter set name must be text")
    if name not in PARAM_SETS:
        raise MlKemError(f"unsupported ML-KEM parameter set: {name}")
    params = dict(PARAM_SETS[name])
    for key, value in params.items():
        _require_nat(value, f"parameter {key}")
    return params


def verify_ntt_vectors() -> dict[str, Any]:
    rows: list[dict[str, Any]] = []
    for vector in deterministic_vectors():
        left = validate_poly(vector["left"], f"{vector['name']} left")
        right = validate_poly(vector["right"], f"{vector['name']} right")
        roundtrip_ok = intt(ntt(left)) == left
        product_schoolbook = negacyclic_convolution(left, right)
        product_ntt = intt(multiply_ntts(ntt(left), ntt(right)))
        mul_ok = product_ntt == product_schoolbook
        rows.append(
            {
                "name": vector["name"],
                "roundtrip_ok": roundtrip_ok,
                "mul_equiv_ok": mul_ok,
                "product_sha256": hashlib.sha256(
                    ",".join(str(value) for value in product_schoolbook).encode("ascii")
                ).hexdigest(),
            }
        )
        if not roundtrip_ok or not mul_ok:
            raise MlKemError(f"NTT vector verification failed for {vector['name']}")
    return {"vectors_checked": len(rows), "rows": rows, "all_ok": True}


def verify_param_set(name: str) -> dict[str, Any]:
    params = validate_param_set(name)
    arithmetic = verify_zeta_order()
    zetas = compute_zetas()
    table_ok = len(zetas) == 128 and zetas[0] == 1 and zetas == ZETAS
    if not table_ok:
        raise MlKemError("zetas table verification failed")
    vector_report = verify_ntt_vectors()
    return {
        "param_set": name,
        "parameters": params,
        "q": Q,
        "n": N,
        "zeta": ZETA,
        "inv128": INV128,
        "zetas": zetas,
        "zetas_sha256": hashlib.sha256(
            ",".join(str(value) for value in zetas).encode("ascii")
        ).hexdigest(),
        "arithmetic": arithmetic,
        "ntt_vectors": vector_report,
    }
