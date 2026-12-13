"""Generate kernel-checkable scalar interpolation stages for one chart response entry."""

import argparse
import sys
import types
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'scripts'), str(ROOT / 'code')]
if sys.platform == 'win32':
    sys.modules.setdefault('resource', types.ModuleType('resource'))

from generate_pressure_obstruction import Jet, invert_polynomial_jet
from sympy import GF
from sympy.polys.fields import field
from verify_cmp_certificates import t3_laurent, t3_response


WITNESSES = {
    (4, 73): ((1, 1, 3, -1, 7), (14, 2), (51, 35, 9)),
    (4, 113): ((1, 1, 3, -1, 7), (59, 87), (108, 7, 51)),
    (6, 73): ((4, 2, 7, -1, 9), (8, 26), (64, 14, 42)),
    (6, 113): ((4, 2, 7, -1, 9), (42, 60), (22, 74, 112)),
    (7, 73): ((4, 2, 7, -1, 9), (3, 5), None),
    (7, 113): ((4, 2, 7, -1, 9), (3, 5), None),
}


def vec(xs):
    return ', '.join(map(str, xs))


def generate(args):
    chart, prime, row, column = args.chart, args.prime, args.row, args.column
    (eta_num, w_num, w_den, p_num, p_den), (cosine, cubic), completion = WITNESSES[(chart, prime)]
    a_den = 1 if chart == 4 else 5
    extras = (1, 2, 1, 3, 2) if chart == 7 else (0, 0, 0, 0, 0)
    field_of_d, d = field('d', GF(prime))
    one = field_of_d.one
    a, w, p = eta_num*one/a_den, w_num*one/w_den, p_num*one/p_den
    i4, p4, sine, odd1, odd3 = (field_of_d(n) for n in extras)
    evaluate, _, K, S = t3_response(a, w, p, field_of_d(cosine), field_of_d(cubic),
                                   d, i4, p4, sine, odd1, odd3)
    symbol = (K if column == 'K' else S)[row]
    if not symbol:
        raise ValueError('The current witness generator expects nonzero entries.')
    numerator, pole = t3_laurent(d * symbol, prime)
    assert pole == 0
    bound = 2 if row == 0 else 4
    powers = [int(numerator.nth(j)) % prime for j in range(bound + 2)]
    assert numerator.degree() <= bound + 1
    frequencies = list(range(1, bound + 3))
    values = [int(numerator.eval(point)) % prime for point in frequencies]

    x = ('chartSevenParameters F' if chart == 7 else
         f'⟨-1/7,1/3,1,{cosine},{cubic},0,0,0,0,0⟩' if chart == 4 else
         f'⟨-1/9,881/2800,4/5,{cosine},{cubic},0,0,0,0,0⟩')
    y = 'chartSevenCompletionCandidate F' if chart == 7 else f'⟨{vec(completion)}⟩'
    name = f'Chart{chart}Linear{column}{row}F{prime}'
    k, t = (1, 0) if column == 'K' else (0, 1)
    range_name = ('First', 'Differential', 'Algebraic')[row]
    eta_nonzero = '(by decide +kernel)'
    extra_check = ' (by decide +kernel)' if row == 0 else ''
    header = f'''import GarrenBoozer.Generic.LinearCoefficientSpecialization
import GarrenBoozer.Generic.LinearCubicSubprincipal
import GarrenBoozer.Generic.FrequencyInterpolation
import GarrenBoozer.Generic.FrequencyQuotientEvaluation
import GarrenBoozer.Generic.RationalWitnessParameters

namespace GarrenBoozer.Generic.{name}

open Polynomial LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime {prime}) := ⟨by decide⟩
private instance : NeZero (2 : ZMod {prime}) := ⟨by decide +kernel⟩
private instance : NeZero (3 : ZMod {prime}) := ⟨by decide +kernel⟩
private abbrev F := ZMod {prime}
def x : CircularParameters F := {x}
def y : CircularCompletion F := {y}
private def response := circularLinearFrequencyRows x y 1 {k} {t} {row}
private def scalarValue (d : Fˣ) : F := d.val * LaurentPolynomial.eval₂ (RingHom.id F) d response

def clearedPolynomial : Polynomial F := lowPolynomial ![{vec(powers)}]

private theorem clearedPolynomial_degree : clearedPolynomial.natDegree ≤ {bound+1} := by
  classical
  by_cases h : clearedPolynomial = 0
  · simp [h]
  · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr (degree_lowPolynomial_lt _))
'''
    stages = []
    for d_i, value in zip(frequencies, values, strict=True):
        stages.append(f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem at_{d_i} : scalarValue (Units.mk0 ({d_i} : F) (by decide)) = {value} := by
  rw [scalarValue,response,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel
''')
    cases = '|'.join('rfl' for _ in frequencies)
    finish = '\n'.join(f'  · rw [at_{d_i}]\n    simp only [clearedPolynomial,lowPolynomial,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]\n    decide +kernel'
                       for d_i in frequencies)
    footer = f'''theorem cleared_identity : LaurentPolynomial.T 1*circularLinearFrequencyRows x y 1 {k} {t} {row} =
    clearedPolynomial.toLaurent := by
  let points : Finset F := {{{vec(frequencies)}}}
  have hG : LaurentRange (-1) ({bound} : ℕ) response :=
    circularLinearFrequency{range_name}Row_range _ _ _ _ _ (by decide +kernel) {eta_nonzero}{extra_check}
  have hcard : {bound}+1 < points.card := by decide +kernel
  have hd : ∀ d ∈ points, d ≠ 0 := by
    intro d hm
    simp only [points,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with {cases} <;> decide
  refine hG.eq_poleCleared_of_evaluations _ clearedPolynomial_degree points hcard hd ?_
  intro d hm
  change scalarValue (Units.mk0 d (hd d hm)) = _
  have hm' := hm
  simp only [points,Finset.mem_insert,Finset.mem_singleton] at hm'
  rcases hm' with {cases}
{finish}

end

end GarrenBoozer.Generic.{name}
'''
    args.out.mkdir(parents=True, exist_ok=True)
    output = args.out / (name + '.lean')
    output.write_text('\n'.join([header, *stages, footer]), encoding='utf-8')
    print(output, 'coefficients', powers, 'values', values)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--chart', type=int, required=True, choices=(4, 6, 7))
    parser.add_argument('--prime', type=int, required=True, choices=(73, 113))
    parser.add_argument('--row', type=int, required=True, choices=(0, 1, 2))
    parser.add_argument('--column', required=True, choices=('K', 'S'))
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    inverse = Jet.inverse
    Jet.inverse = lambda value: invert_polynomial_jet(value) if hasattr(value.a, 'ring') else inverse(value)
    try:
        generate(args)
    finally:
        Jet.inverse = inverse
