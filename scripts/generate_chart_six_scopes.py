"""Generate exact Lean certificate modules for six- and seven-dimensional quotients."""

import argparse
import json
from pathlib import Path
import re

from generate_chart_four_scopes import TRACE_KEYS, coordinate_value, cubic_trace, stages, targets_proof, template, vector
from replay_chart_six_coordinates import CHART_FACTORS, factor_trace
from split_chart_seven_mod113_forcing import split as split_seven_mod113_forcing


def inputs(prime, data):
    k, t = map(coordinate_value, data['amplitude'])
    _, sigma1, sigma2 = map(coordinate_value, data['stages']['sigma'])
    cosine, cubic = data['cosine_cubic']
    mean, b30, shear = data['completion']
    tail = data['tail']
    additional = ','.join(map(str, data.get('additional', (0, 0, 0, 0, 0))))
    return f'''abbrev F := ZMod {prime}
abbrev modulusTail : Fin {len(tail)} → F := {vector(tail)}
theorem modulusRegular : modulusTail 0 ≠ 0 := by decide +kernel
abbrev R := FrequencyQuotientCoordinates modulusTail
abbrev A := AmplitudeTwo R
def x : CircularParameters F := ⟨-1/9,881/2800,4/5,{cosine},{cubic},{additional}⟩
def y : CircularCompletion F := ⟨{mean},{b30},{shear}⟩
def d : Rˣ := frequencyRootUnit modulusTail modulusRegular
def S : F →+* R := scalarHom modulusTail
def E : F →+* A := AmplitudeTwo.scalar.comp S
def D : A →+ A := evaluatedFrequencyAngle d.val
def k : R := {k}
def t : R := {t}

private def tiltFirst : R :=
  d⁻¹.val * (-(2 * S x.w * (1 - (S x.eta)^4) * k + 2 * (S x.eta)^2 * t))

private def tiltSecond (first : R) : R :=
  S (2⁻¹ : F) * d⁻¹.val *
    (-(S x.w * (first^2 + (7 * (S x.eta)^4 - 3) * k^2) - 4 * (S x.eta)^2 * k * t))

set_option maxRecDepth 8192 in
private theorem tiltFirst_checked : tiltFirst = {sigma1} := by
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem tiltSecond_checked : tiltSecond {sigma1} = {sigma2} := by
  ext i
  fin_cases i <;> decide +kernel

def κ : A := ⟨1, k, 0⟩
def τ : A := ⟨0, t, 0⟩
def ν : A := amplitudeInverse κ 1
def σ : A := ⟨0, {sigma1}, {sigma2}⟩

theorem chartSix_factorQuadraticRows73_input (j : Fin 3) :
    circularQuadraticCoefficientRows x y S d k t j = (rows x y E D κ τ ν σ j).quadratic := by
  change (rows x y E D κ τ ν ⟨0, tiltFirst, tiltSecond tiltFirst⟩ j).quadratic = _
  rw [tiltFirst_checked, tiltSecond_checked]
  rfl

def a : A := E x.eta * ν
def c : A := κ * E x.eta⁻¹
def b : A := σ * c
def q₁ : Shape A := leading a b c (D a) (D b) (D c)
def P : Targets A := targets x y E

theorem mapBaseTargets73 : (targets x y (RingHom.id _)).map E = P := by
  simpa only [P, RingHom.comp_id] using targets_map x y (RingHom.id _) E'''


def row_vector(rows):
    return '⟨![' + ', '.join(map(vector, rows)) + '] j⟩'


def leading_certificate(trace):
    proofs = []
    reductions = {'nu': '', 'a': 'rw [a, leading_nu_checked] <;> ', 'c': 'rw [c] <;> ',
                  'b': 'rw [b, leading_c_checked] <;> '}
    for name, term in [('nu', 'ν'), ('a', 'a'), ('c', 'c'), ('b', 'b')]:
        amplitude = '⟨'+', '.join(map(coordinate_value, trace['leading'][name]))+'⟩'
        proofs.append(f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leading_{name}_checked : {term} = {amplitude} := by
  {reductions[name]}ext i <;> fin_cases i <;> decide +kernel''')
    for label, field, i, j in [('tangentPitch00', 'pitch', 0, 0), ('tangentCovU10', 'covU', 1, 0),
                                ('tangentCovU01', 'covU', 0, 1), ('tangentCovV10', 'covV', 1, 0),
                                ('tangentCovV01', 'covV', 0, 1)]:
        value = trace['targets'][field][i+j][j]
        proofs.append(targets_proof(label, field, i, j, value, public=True))
    return '\n\n'.join(proofs)


def reuse_leading(stage, text):
    names = ['leading_a_checked', 'leading_b_checked', 'leading_c_checked', 'leading_nu_checked']
    if stage == 'Stage':
        names += ['tangentPitch00', 'tangentCovU10', 'tangentCovU01', 'tangentCovV10', 'tangentCovV01']
    before = '  try simp only [' + ', '.join(names) + ']\n'
    return re.sub(r'(?m)^  ext [ik](?= <;> fin_cases|\n  fin_cases)', lambda m: before+m[0], text)


def forcing(trace):
    return f'''theorem chartSix_actualForcing73 (j : Fin 3) :
    circularQuadraticCoefficientRows x y S d k t j = {row_vector(trace['force'])} := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl
  · exact chartSix_factorQuadraticFirst73
  · exact chartSix_factorQuadraticSecond73
  · exact chartSix_factorQuadraticThird73'''


def determinant(trace):
    first_k, first_t = map(coordinate_value, trace['first'])
    q = coordinate_value(trace['Q'])
    entries = [('FirstCurvature', 'firstCurvature', '1 1 0 0', first_k),
               ('FirstTorsion', 'firstTorsion', '1 0 1 0', first_t)]
    for column, argument, key in (('Curvature', '1 0', 'doubled_k'), ('Torsion', '0 1', 'doubled_t')):
        entries.extend((f'Doubled{column}{j}', f'doubled{column}{j}', f'2 {argument} {j}', coordinate_value(value))
                       for j, value in enumerate(trace[key]))
    for stage, name, arguments, value in entries:
        yield stage, f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem {name} : circularLinearCoefficientRows x y S d {arguments} = {value} := by
  ext i
  fin_cases i <;> decide +kernel''', (name,)

    yield 'Det', f'''private theorem doubledCurvature (j : Fin 3) :
    circularLinearCoefficientRows x y S d 2 1 0 j = {row_vector(trace['doubled_k'])} := by
  fin_cases j
  · exact doubledCurvature0
  · exact doubledCurvature1
  · exact doubledCurvature2

private theorem doubledTorsion (j : Fin 3) :
    circularLinearCoefficientRows x y S d 2 0 1 j = {row_vector(trace['doubled_t'])} := by
  fin_cases j
  · exact doubledTorsion0
  · exact doubledTorsion1
  · exact doubledTorsion2

set_option maxRecDepth 8192 in
theorem chartSix_actualObstruction73 :
    coordinateLaurentEvaluation modulusTail modulusRegular (circularCanonicalObstructionRaw x y) = {q} := by
  change LaurentPolynomial.eval₂ S d (circularCanonicalObstructionRaw x y) = {q}
  have hk : d.val^2*({first_t} : R) = k := by
    ext i
    fin_cases i <;> decide +kernel
  have ht : -(d.val^2*({first_k} : R)) = t := by
    ext i
    fin_cases i <;> decide +kernel
  simp only [circularCanonicalObstructionRaw_eval₂_coefficients,firstCurvature,firstTorsion,
    hk,ht,doubledCurvature,doubledTorsion,chartSix_actualForcing73]
  ext i
  fin_cases i <;> decide +kernel''', ('chartSix_actualObstruction73',)


def prepare(prime, factor, chart, output, trace_path, audits, through):
    split_mixed_curl = chart == 7 and prime == 113
    trace = (json.loads(trace_path.read_text(encoding='utf-8')) if trace_path else
             factor_trace(prime, factor, chart, raw_cubic=split_mixed_curl))
    if trace['tail'] != CHART_FACTORS[chart][prime][factor]:
        raise ValueError('the replay modulus does not match the requested factor')
    cubic = cubic_trace()
    triples = {tuple(map(tuple, cubic[key])): trace['stages'][key] for key in TRACE_KEYS}
    chart_word = {6: 'Six', 7: 'Seven'}[chart]
    ns = f'Chart{chart_word}{factor.title()}{prime}'
    cache_leading = len(trace['tail']) >= 4
    destination = output / 'GarrenBoozer/Generic'
    destination.mkdir(parents=True, exist_ok=True)
    previous = None

    def adapt(text):
        text = text.replace('chartFour_scalar', 'chartSix_factor').replace('chartSix_', f'chart{chart_word}_')
        if chart == 6:
            text = text.replace('private theorem rows_cubic_zero', 'theorem rows_cubic_zero')
            text = text.replace('private theorem rows_cubic_later', 'theorem rows_cubic_later')
        text = re.sub(r'(?<=[a-zA-Z_])73(?=\b|_)', str(prime), text)
        return text.replace('ZMod 73', f'ZMod {prime}').replace('Nat.Prime 73', f'Nat.Prime {prime}')

    def write_stage(stage, modules, body, declarations):
        name = ns+stage
        imports = '\n'.join('import GarrenBoozer.Generic.'+module for module in modules)
        header = (f'\n\nnamespace GarrenBoozer.Generic.{ns}\n\n'
                  'open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix LaurentPolynomial\n\n'
                  'noncomputable section\n\n'
                  f'private instance : Fact (Nat.Prime {prime}) := ⟨by decide⟩\n\n')
        footer = f'\n\nend\n\nend GarrenBoozer.Generic.{ns}'
        if audits:
            footer += '\n\n' + '\n'.join('#print axioms GarrenBoozer.Generic.'+ns+'.'+adapt(n) for n in declarations)
        source = imports+header+adapt(body)+footer+'\n'
        if split_mixed_curl and stage == 'Forcing':
            source = split_seven_mod113_forcing(source, trace)
        (destination / (name+'.lean')).write_text(source, encoding='utf-8')
        print(name)
        return name

    base_modules = ['ChartSevenCubicQuadraticStage73', 'CircularCoefficientTargetMap',
                    'DiskTermProducts', 'CubicDiskProducts']
    if cache_leading:
        previous = write_stage('Input', base_modules, inputs(prime, trace),
                               ('chartSix_factorQuadraticRows73_input',))
        if through == 'Input':
            return
        previous = write_stage('Leading', [previous], leading_certificate(trace),
                               ('leading_nu_checked', 'leading_a_checked', 'leading_c_checked', 'leading_b_checked'))
        if through == 'Leading':
            return
    for stage, names in stages.items():
        modules = [previous] if previous else base_modules
        formula = '\n\n'.join(template(name, trace, triples, quotient=True) for name in names)
        if cache_leading:
            formula = reuse_leading(stage, formula)
        elif stage == 'Stage':
            formula = inputs(prime, trace)+'\n\n'+formula
        if stage == 'Forcing':
            formula += '\n\n'+forcing(trace)
        declarations = {
            'Stage': ('chartSix_factorQuadraticRows73_input','z₂20_checked','z₂11_checked','z₂02_checked'),
            'QuadraticShape': ('x₂20_checked','x₂11_checked','x₂02_checked','y₂11_checked','y₂02_checked','q₂_eq'),
            'QuadraticCurl': ('F₂10_checked','F₂01_checked','h₂_checked','chartSix_factorQuadraticFirst73'),
            'CubicShape': ('z₃30_checked','z₃21_checked','z₃12_checked','z₃03_checked',
                           'x₃30_checked','x₃21_checked','x₃12_checked','x₃03_checked',
                           'y₃21_checked','y₃12_checked','y₃03_checked'),
            'Forcing': ('F₃20_checked','F₃11_checked','F₃02_checked','chartSix_actualForcing73'),
        }[stage]
        previous = write_stage(stage, modules, formula, declarations)
        if stage == through:
            return
    for stage, formula, declarations in determinant(trace):
        previous = write_stage(stage, [previous], formula, declarations)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('factor', choices=('quadratic', 'cubic', 'quartic', 'plus', 'minus', 'modulus'))
    cli.add_argument('--prime', type=int, choices=(73, 113), default=73)
    cli.add_argument('--chart', type=int, choices=(6, 7), default=6)
    cli.add_argument('--out', type=Path, required=True)
    cli.add_argument('--trace', type=Path)
    cli.add_argument('--no-audit', action='store_true')
    cli.add_argument('--through', choices=('Input', 'Leading', *stages, 'Det'), default='Det')
    args = cli.parse_args()
    if args.factor not in CHART_FACTORS[args.chart][args.prime]:
        cli.error('the selected factor is unavailable for this chart and prime')
    if args.through in {'Input', 'Leading'} and len(CHART_FACTORS[args.chart][args.prime][args.factor]) < 4:
        cli.error('the selected factor checks its inputs in Stage')
    prepare(args.prime, args.factor, args.chart, args.out, args.trace, not args.no_audit, args.through)
