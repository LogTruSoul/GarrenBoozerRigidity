"""Replay the six- or seven-dimensional witness in a finite-field factor quotient."""

import argparse
from fractions import Fraction
import json

from replay_chart_four_coordinates import recurrence_trace, t3_laurent
from sympy import Poly, Symbol


CHART_SIX_FACTORS = {
    73: {'quadratic': [4, 0], 'quartic': [44, 0, 71, 0]},
    113: {'quadratic': [4, 0], 'plus': [59, 12], 'minus': [59, 101]},
}
CHART_SEVEN_FACTORS = {
    73: {'cubic': [25, 7, 49], 'quartic': [58, 6, 3, 15], 'modulus': [63, 45, 39, 18, 64, 15, 64]},
    113: {'modulus': [90, 75, 23, 58, 103, 79, 18]},
}
CHART_FACTORS = {6: CHART_SIX_FACTORS, 7: CHART_SEVEN_FACTORS}


def factor_trace(prime, factor, chart=6, *, raw_cubic=False):
    cosine, cubic = {73: (8, 26), 113: (42, 60)}[prime] if chart == 6 else (3, 5)
    tail = CHART_FACTORS[chart][prime][factor]
    d = Symbol('d')
    n = len(tail)
    modulus = Poly(d**n+sum(value*d**i for i, value in enumerate(tail)), d, modulus=prime)
    inverse = Poly(d, d, modulus=prime).invert(modulus)

    def coordinates(value):
        numerator, pole = t3_laurent(value, prime)
        residue = (numerator*inverse**pole).rem(modulus)
        return [int(residue.nth(i)) % prime for i in range(n)]

    additional = (0, 0, 0, 0, 0) if chart == 6 else (1, 2, 1, 3, 2)
    settings = (Fraction(4, 5), Fraction(2, 7), Fraction(-1, 9), cosine, cubic, *additional)
    result = recurrence_trace(prime, settings, coordinates, raw_cubic=raw_cubic)
    result['tail'] = tail
    result['additional'] = list(additional)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('factor', choices=('quadratic', 'cubic', 'quartic', 'plus', 'minus', 'modulus'))
    parser.add_argument('--prime', type=int, choices=(73, 113), default=73)
    parser.add_argument('--chart', type=int, choices=(6, 7), default=6)
    parser.add_argument('--raw-cubic', action='store_true', help='Include the covariant rows before taking the curl.')
    args = parser.parse_args()
    if args.factor not in CHART_FACTORS[args.chart][args.prime]:
        parser.error('the selected factor is unavailable for this chart and prime')
    print(json.dumps(factor_trace(args.prime, args.factor, args.chart, raw_cubic=args.raw_cubic), indent=2))
