"""Exact integer and rational arithmetic. Public operations return Result(bits, flags)."""
from dataclasses import dataclass
from typing import NamedTuple

MODES = ("RNE", "RTZ", "RDN", "RUP", "RMM", "ROD")
NV, DZ, OF, UF, NX = 16, 8, 4, 2, 1
UNITY = 127


@dataclass(frozen=True)
class Format:
    name: str
    width: int
    m: int
    bias: int
    top: int                # largest positive finite encoding
    layout: str             # ieee, last_nan, finite, or fixed
    mx: bool

    @property
    def policies(self):
        if not self.mx:
            return ("IEEE",)
        return ("SAT", "OVF") if self.layout in ("ieee", "last_nan") else ("SAT",)

    @property
    def emin(self):
        return 1 - self.bias

    @property
    def emax(self):
        return 0 if self.layout == "fixed" else (self.top >> self.m) - self.bias


FORMATS = {f.name: f for f in (
    Format("fp16", 16, 10, 15, 0x7bff, "ieee", False),
    Format("bf16", 16, 7, 127, 0x7f7f, "ieee", False),
    Format("fpnew_e5m2", 8, 2, 15, 0x7b, "ieee", False),
    Format("fpnew_e4m3", 8, 3, 7, 0x77, "ieee", False),
    Format("fp32", 32, 23, 127, 0x7f7fffff, "ieee", False),
)}


class Number(NamedTuple):
    """Exact magnitude n * 2**power. Negative zero has negative=True and n=0."""
    negative: bool
    n: int
    power: int
    kind: str = "finite"


class Result(NamedTuple):
    bits: int
    flags: int


def _scale(fmt, byte):
    if not isinstance(byte, int) or not 0 <= byte <= 255 or (not fmt.mx and byte != UNITY):
        raise ValueError(f"invalid scale {byte} for {fmt.name}")


def decode(fmt, bits, scale=UNITY):
    _scale(fmt, scale)
    if not isinstance(bits, int) or not 0 <= bits < 1 << fmt.width:
        raise ValueError(f"invalid {fmt.name} encoding {bits}")
    if scale == 255:
        return Number(False, 0, 0, "qnan")
    signbit = 1 << (fmt.width - 1)
    neg = bool(bits & signbit)
    if fmt.layout == "fixed":
        return Number(neg, (256 - bits) if neg else bits, scale - UNITY - 6)
    mag = bits & (signbit - 1)
    ef = mag >> fmt.m
    frac = mag & ((1 << fmt.m) - 1)
    if mag > fmt.top:
        if fmt.layout == "last_nan":
            kind = "qnan"
        elif not frac:
            kind = "inf"
        else:
            kind = "qnan" if frac >> (fmt.m - 1) else "snan"
        return Number(neg, 0, 0, kind)
    sig = (1 << fmt.m) + frac if ef else frac
    return Number(neg, sig, max(1, ef) - fmt.bias - fmt.m + scale - UNITY)


def _units(n, shift, neg, mode, denominator=1):
    """Round a positive magnitude n / (denominator * 2**shift), using the sign for directed modes."""
    if shift <= 0:
        n <<= -shift
        if denominator == 1:
            return n, False
    else:
        denominator <<= shift
    whole, rem = divmod(n, denominator)
    if not rem:
        return whole, False
    if mode in ("RNE", "RMM"):
        twice = rem * 2
        increment = twice > denominator or (twice == denominator and (mode == "RMM" or whole & 1))
    elif mode == "ROD":
        increment = not (whole & 1)
    else:
        increment = (mode == "RDN" and neg) or (mode == "RUP" and not neg)
    return whole + int(bool(increment)), True


def _nan(fmt, invalid):
    if fmt.layout in ("fixed", "finite"):
        return Result(fmt.top, NV)
    bits = fmt.top + 1
    if fmt.layout == "ieee":
        bits += 1 << (fmt.m - 1)
    return Result(bits, NV if invalid else 0)


def _limit(fmt, policy, neg, mode, infinite):
    sign = int(neg) << (fmt.width - 1)
    if fmt.layout == "fixed":
        return Result(128 if neg else 127, NV)
    flags = 0 if infinite else OF | NX
    if policy == "OVF" and fmt.layout == "last_nan":
        return Result(fmt.top + 1, flags)
    goes_to_inf = (infinite or policy == "OVF" or mode in ("RNE", "RMM")
                   or (mode == "RDN" and neg) or (mode == "RUP" and not neg))
    mag = fmt.top + int(policy != "SAT" and goes_to_inf)
    return Result(sign | mag, flags)


def _pack(x, fmt, mode, policy, denominator=1):
    """Pack x / denominator; a finite caller supplies a positive integer divisor."""
    neg, n, power, kind = x
    if kind in ("snan", "qnan"):
        return _nan(fmt, kind == "snan")
    if kind == "inf":
        return _limit(fmt, policy, neg, mode, True)
    if fmt.layout == "fixed":
        q, lost = _units(n, -6 - power, neg, mode, denominator)
        if q > (128 if neg else 127):
            return _limit(fmt, policy, neg, mode, False)
        return Result((-q if neg else q) & 255, NX if lost else 0)
    sign = int(neg) << (fmt.width - 1)
    if not n:
        return Result(sign, 0)
    exponent = n.bit_length() - denominator.bit_length()
    if denominator != 1:
        # Test n/d against the binary order suggested by the bit lengths.
        exponent -= (n << max(-exponent, 0)) < (denominator << max(exponent, 0))
    exponent += power
    binade = max(exponent, fmt.emin)
    q, lost = _units(n, binade - fmt.m - power, neg, mode, denominator)
    # The addition also packs the carry at a binade or subnormal/normal boundary.
    code = ((binade + fmt.bias - 1) << fmt.m) + q
    if code > fmt.top:
        return _limit(fmt, policy, neg, mode, False)
    flags = NX if lost else 0
    if lost and exponent < fmt.emin:
        unbounded, _ = _units(n, exponent - fmt.m - power, neg, mode, denominator)
        if exponent + int(unbounded == 2 << fmt.m) < fmt.emin:
            flags |= UF
    return Result(sign | code, flags)


def _controls(fmt, mode, policy):
    policy = fmt.policies[0] if policy is None else policy
    if mode not in MODES or policy not in fmt.policies:
        raise ValueError(f"invalid {fmt.name} controls {mode}/{policy}")
    return policy


def _product(x, y):
    sign = x.negative ^ y.negative
    kinds = (x.kind, y.kind)
    if "snan" in kinds or "qnan" in kinds:
        return Number(sign, 0, 0, "snan" if "snan" in kinds else "qnan")
    if "inf" in kinds:
        invalid = any(v.kind == "finite" and v.n == 0 for v in (x, y))
        # The signaling token carries the invalid exception into the final pack.
        return Number(sign, 0, 0, "snan" if invalid else "inf")
    return Number(sign, x.n * y.n, x.power + y.power)


def dot(fmt_a, a, fmt_b, b, dst, acc, mode="RNE", *, scale_a=UNITY, scale_b=UNITY):
    """One final rounding of sum_i(a[i] * b[i]) + acc. acc uses dst's encoding."""
    if dst.mx:
        raise ValueError("expected an ordinary floating accumulator and destination")
    _controls(dst, mode, None)
    a, b = tuple(a), tuple(b)
    if not a or len(a) != len(b):
        raise ValueError("expected two nonempty vectors of equal length")
    terms = [decode(dst, acc)]
    for aw, bw in zip(a, b):
        terms.append(_product(decode(fmt_a, aw, scale_a), decode(fmt_b, bw, scale_b)))
    inf_signs = {t.negative for t in terms if t.kind == "inf"}
    # This study gives quiet NaN priority over an otherwise pure
    # infinity-sign conflict. Invalid products and sNaNs still raise NV.
    invalid = any(t.kind == "snan" for t in terms) or (
        len(inf_signs) == 2 and not any(t.kind == "qnan" for t in terms))
    if invalid or any(t.kind == "qnan" for t in terms):
        return _nan(dst, invalid)
    if inf_signs:
        return _pack(Number(inf_signs.pop(), 0, 0, "inf"), dst, mode, "IEEE")
    power = min(t.power for t in terms)
    total = sum((-t.n if t.negative else t.n) << (t.power - power) for t in terms)
    neg = total < 0
    if not total:
        signs = {t.negative for t in terms}
        neg = signs.pop() if len(signs) == 1 else mode == "RDN"
    return _pack(Number(neg, abs(total), power), dst, mode, "IEEE")


def expanding_dot(src, a, b, c, d, dst, e, mode="RNE"):
    """ExSdotp: a*b + c*d + e."""
    return dot(src, (a, c), src, (b, d), dst, e, mode)


def _evaluate_words(name, a, b, c, d, e, mod, mode):
    src, dst = name.split('_')
    keys = dict(e4='fpnew_e4m3', e5='fpnew_e5m2', h='fp16', b='bf16', s='fp32')
    f, out = FORMATS[keys[src]], FORMATS[keys[dst]]
    mask = mod << (f.width - 1)
    return expanding_dot(f, a ^ mask, b, c ^ mask, d, out, e, MODES[mode])


def replay():
    counts = [0, 0]
    for group, file in enumerate(('witnesses', 'regressions')):
        with open(f'tests/{file}.txt') as handle:
            for line in handle:
                name, *values = line.split()
                a,b,c,d,e,mod,mode,word,bits,_,_ = (int(x,16) for x in values)
                got = _evaluate_words(name,a,b,c,d,e,mod,mode)
                if got != (word,bits):
                    raise ValueError((line,got))
                counts[group] += 1
    if counts != [17,624]:
        raise ValueError(counts)
    printed = 0
    with open('results/examples.txt') as handle:
        for line in handle:
            pair, *fields = line.split()
            args = [int(x, 16) for x in fields[:5]]
            report = dict(x.split('=') for x in fields[5:])
            got = _evaluate_words(pair, *args, int(report['mod']), int(report['rm']))
            for key in ('int', 'ref', 'narrow', 'zone'):
                if got != tuple(int(x, 16) for x in report[key].split('/')):
                    raise ValueError((key, line, got))
            printed += 1
    if printed != 34:
        raise ValueError(printed)
    print(f'Exact Python replay passed for 17 examples, 624 regression rows and {printed} printed traces.',flush=True)


if __name__ == '__main__':
    replay()
