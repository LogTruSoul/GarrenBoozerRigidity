"""Use the interpolated columns in a six-dimensional witness factor."""

import argparse
from pathlib import Path

from generate_chart_four_scopes import coordinate_value
from replay_chart_six_coordinates import CHART_SIX_FACTORS, factor_trace


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('factor', choices=('quadratic','quartic','plus','minus'))
parser.add_argument('--prime', type=int, choices=(73,113), default=73)
parser.add_argument('--out', required=True, type=Path)
args = parser.parse_args()
factor = args.factor
prime = args.prime
if factor not in CHART_SIX_FACTORS[prime]:
    parser.error('the factor is unavailable for the selected prime')
trace = factor_trace(prime, factor, 6)
prefix = f'ChartSix{factor.title()}{prime}'
namespace = f'GarrenBoozer.Generic.{prefix}'
path = args.out / 'GarrenBoozer' / 'Generic'
path.mkdir(parents=True, exist_ok=True)
columns = [(symbol, a, b, row, value) for symbol, a, b in [('K',1,0),('S',0,1)]
           for row, value in enumerate(trace['doubled_k' if symbol == 'K' else 'doubled_t'])]
imports = '\n'.join(f'import GarrenBoozer.Generic.Chart6Linear{s}{j}F{prime}' for s, _, _, j, _ in columns)


def header(extra):
    return f'''import {namespace}Forcing
import GarrenBoozer.Generic.FrequencyScaleSpecialization
import GarrenBoozer.Generic.LinearFirstRowInterpolation
{extra}

namespace {namespace}

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime {prime}) := ⟨by decide⟩

noncomputable section
'''


def write(name, source):
    (path / f'{prefix}{name}.lean').write_text(source+f'\nend\n\nend {namespace}\n', encoding='utf-8')


def response(symbol, a, b, row, value, doubled):
    module = f'Chart6Linear{symbol}{row}F{prime}'
    name = f'doubled{symbol}{row}' if doubled else f'first{symbol}'
    unit = 'doubledUnit' if doubled else 'd'
    scale = 2 if doubled else 1
    scale_rewrite = '  rw [at_doubled_frequency]\n' if doubled else ''
    return f'''set_option maxRecDepth 8192 in
theorem {name} : circularLinearCoefficientRows x y S d {scale} {a} {b} {row} = {coordinate_value(value)} := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
{scale_rewrite}  have hColumn : T 1 * circularLinearFrequencyRows x y 1 {a} {b} {row} =
      {module}.clearedPolynomial.toLaurent := {module}.cleared_identity
  rw [eval₂_eq_of_cleared_frequency S {unit} _ {module}.clearedPolynomial hColumn]
  simp only [{module}.clearedPolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel
'''


two = '''private def two : Fˣ := Units.mk0 2 (by decide)
private def doubledUnit : Rˣ := Units.map S.toMonoidHom two * d

private theorem at_doubled_frequency (a b : F) (j : Fin 3) :
    LaurentPolynomial.eval₂ S d (circularLinearFrequencyRows x y 2 a b j) =
      LaurentPolynomial.eval₂ S doubledUnit (circularLinearFrequencyRows x y 1 a b j) :=
  circularLinearFrequencyRows_eval₂_scale x y S d two a b j
'''

responses = [response(s, a, b, j, value, True) for s, a, b, j, value in columns]
responses += [response(s, a, b, 0, value, False) for (s,a,b),value in
              zip([('K',1,0),('S',0,1)], trace['first'])]
write('Columns', header(imports)+two+'\n'+'\n'.join(responses))

first_k, first_t = map(coordinate_value, trace['first'])
doubled_k = ','.join('!['+','.join(map(str,value))+']' for value in trace['doubled_k'])
doubled_s = ','.join('!['+','.join(map(str,value))+']' for value in trace['doubled_t'])
write('Obstruction',header(f'import {namespace}Columns')+f'''
private theorem doubledK (j : Fin 3) : circularLinearCoefficientRows x y S d 2 1 0 j = ⟨![{doubled_k}] j⟩ := by
  fin_cases j
  · exact doubledK0
  · exact doubledK1
  · exact doubledK2

private theorem doubledS (j : Fin 3) : circularLinearCoefficientRows x y S d 2 0 1 j = ⟨![{doubled_s}] j⟩ := by
  fin_cases j
  · exact doubledS0
  · exact doubledS1
  · exact doubledS2

set_option maxRecDepth 8192 in
theorem chartSix_actualObstruction{factor.title()}{prime} :
    coordinateLaurentEvaluation modulusTail modulusRegular (circularCanonicalObstructionRaw x y) = {coordinate_value(trace['Q'])} := by
  change LaurentPolynomial.eval₂ S d (circularCanonicalObstructionRaw x y) = _
  have hk : d.val^2 * ({first_t} : R) = k := by
    ext i
    fin_cases i <;> decide +kernel
  have ht : -(d.val^2 * ({first_k} : R)) = t := by
    ext i
    fin_cases i <;> decide +kernel
  simp only [circularCanonicalObstructionRaw_eval₂_coefficients,firstK,firstS,hk,ht,
    doubledK,doubledS,chartSix_actualForcing{prime}]
  ext i
  fin_cases i <;> decide +kernel
''')
