"""Generate scalar Lean certificate modules from the checked recurrence templates."""

import argparse
from ast import literal_eval
import json
from pathlib import Path
import re
from subprocess import check_output
import sys

from replay_chart_four_coordinates import scalar_trace


PROJECT = Path(__file__).resolve().parents[1]
SOURCE = PROJECT / 'GarrenBoozer/Generic'
TRACE_KEYS = (
    'Z_20', 'Z_11', 'Z_02', 'X_20', 'X_11', 'X_02', 'Ypart_11', 'Ypart_02',
    'F2_10', 'F2_01', 'h_20', 'Z_30', 'Z_21', 'Z_12', 'Z_03',
    'X_30', 'X_21', 'X_12', 'X_03', 'Ypart_21', 'Ypart_12', 'Ypart_03',
    'F3_20', 'F3_11', 'F3_02', 'h_30',
)
stages = {
    'Stage': ['QuadraticStage'],
    'QuadraticShape': ['QuadraticNormal', 'QuadraticBinormal'],
    'QuadraticCurl': ['QuadraticCurl', 'QuadraticCurlU', 'QuadraticFirstRow'],
    'CubicShape': ['FactorTangentOrderThree', 'FactorNormalOrderThree', 'FactorBinormalOrderThree'],
    'Forcing': ['FactorCurlOrderThree', 'Obstruction'],
}


def cubic_trace():
    script = PROJECT / 'scripts/replay_chart_seven_coordinates.py'
    output = check_output([sys.executable, '-B', str(script), 'Qtrace'], encoding='utf-8')
    return {line.partition(' [')[0]: literal_eval('[' + line.partition(' [')[2])
            for line in output.splitlines() if ' [' in line}


def vector(values):
    return '![' + ', '.join(map(str, values)) + ']'


def coordinate_value(value):
    return '⟨' + vector(value) + '⟩' if isinstance(value, list) else str(value)


def cubic_body(name):
    path = SOURCE / ('ChartSevenCubic' + name + '73.lean')
    content = path.read_text(encoding='utf-8')
    text = content.split('namespace ChartSevenCubic73', 1)[1].split('end ChartSevenCubic73', 1)[0]
    text = '\n'.join(line for line in text.splitlines() if not line.startswith(('open ', 'private instance ')))
    if name == 'QuadraticStage':
        text = text[text.index('noncomputable def z₂ :'):]
    return text.strip().replace('chartSeven_cubic', 'chartFour_scalar').replace('cubic-factor', 'scalar')


def remove_declaration(text, name):
    pattern = rf'(?m)^(?:set_option[^\n]+\n)*(?:private )?theorem {name}\b.*?(?=\n\n|\Z)'
    return re.sub(pattern, '', text, flags=re.S)


def inputs(frequency, data, ns):
    k, t = data['amplitude']
    _, sigma1, sigma2 = data['stages']['sigma']
    cosine, cubic = data.get('cosine_cubic', (14, 2))
    mean, b30, shear = data['completion']
    return f'''namespace GarrenBoozer.Generic.{ns}

open DiskCoefficientEvaluation NearAxis Matrix LaurentPolynomial

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

abbrev F := ZMod 73
abbrev A := AmplitudeTwo F
def x : CircularParameters F := ⟨-1/7,1/3,1,{cosine},{cubic},0,0,0,0,0⟩
def y : CircularCompletion F := ⟨{mean},{b30},{shear}⟩
def d : Fˣ := Units.mk0 {frequency} (by decide)
def S := RingHom.id F
def E : F →+* A := AmplitudeTwo.scalar.comp S
def D : A →+ A := evaluatedFrequencyAngle d.val
def k : F := {k}
def t : F := {t}

private def tiltFirst : F :=
  d⁻¹.val * (-(2 * S x.w * (1 - (S x.eta)^4) * k + 2 * (S x.eta)^2 * t))

private def tiltSecond (first : F) : F :=
  S (2⁻¹ : F) * d⁻¹.val *
    (-(S x.w * (first^2 + (7 * (S x.eta)^4 - 3) * k^2) - 4 * (S x.eta)^2 * k * t))

private theorem tiltFirst_checked : tiltFirst = {sigma1} := by decide +kernel
private theorem tiltSecond_checked : tiltSecond {sigma1} = {sigma2} := by decide +kernel

def κ : A := ⟨1, k, 0⟩
def τ : A := ⟨0, t, 0⟩
def ν : A := amplitudeInverse κ 1
def σ : A := ⟨0, {sigma1}, {sigma2}⟩

theorem chartFour_scalarQuadraticRows73_input (j : Fin 3) :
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


def targets_proof(name, field, i, j, n, zero=False, public=False):
    expression = '0' if zero else f'E {n}'
    extra = ', ← E.map_zero' if zero else ''
    visibility = '' if public else 'private '
    return f'''{visibility}theorem {name} : P.{field}.coeff {i} {j} = {expression} := by
  rw [← mapBaseTargets73{extra}]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).{field}.coeff {i} {j} = {n})'''


def template(name, trace, triples, quotient=False):
    text = cubic_body(name)
    if name == 'Obstruction':
        text = text.split('/-- The actual canonical obstruction', 1)[0].rstrip()
    for unused in ('mapBaseTargets73', 'z₂_quadratic_const', 'chartFour_scalarTangent20Quadratic_const73',
                   'covUCoeff73', 'covVCoeff73'):
        text = remove_declaration(text, unused)
    text = re.sub(r'(?m)^/-- The constant coordinate[^\n]+\n', '', text)
    if name == 'FactorTangentOrderThree':
        text = remove_declaration(text, 'covU20_73') if 'covU20_73' not in text.partition('z₃_formulas')[2] else text
    pattern = re.compile(r'⟨⟨!\[([\d, ]+)\]⟩,\s*⟨!\[([\d, ]+)\]⟩,\s*⟨!\[([\d, ]+)\]⟩⟩')
    def scalar_amplitude(match):
        key = tuple(tuple(map(int, group.split(','))) for group in match.groups())
        return '⟨' + ', '.join(map(coordinate_value, triples[key])) + '⟩'
    text = pattern.sub(scalar_amplitude, text)
    if not quotient:
        text = re.sub(r'ext [ik] <;> fin_cases [ik] <;> decide \+kernel',
                      'apply AmplitudeTwo.ext <;> decide +kernel', text)
        text = re.sub(r'ext i\n    fin_cases i <;> decide \+kernel', 'decide +kernel', text)
    for old, new in zip(([67,11,23], [71,52,49], [12,20,4]), trace['force']):
        text = re.sub(r'⟨!\[\s*' + r',\s*'.join(map(str, old)) + r'\s*\]⟩', coordinate_value(new), text)

    values = trace['targets']
    def coefficient(match):
        private, label, field, i, j, rhs = match.groups()
        i, j = int(i), int(j)
        n = values[field][i+j][j]
        return targets_proof(label, field, i, j, n, rhs == '0' and n == 0, not private)
    direct = (r'(?m)^(private )?theorem (\w+_73) : P\.(pitch|metric|jacobian|covU|covV)'
              r'\.coeff (\d) (\d) = (0|E \d+).*?(?=\n\n|\n(?:set_option|private theorem|theorem)\b|\Z)')
    text = re.sub(direct, coefficient, text, flags=re.S)
    for prefix, field in [('metric', 'metric'), ('jacobian', 'jacobian'), ('pitch', 'pitch')]:
        def update(match):
            i, j = map(int, match.groups())
            return f'{prefix}Coeff73 {i} {j} {values[field][i+j][j]}'
        text = re.sub(rf'{prefix}Coeff73 (\d) (\d) \d+', update, text)
    text = re.sub(r'(shear_73 : shear = E )\d+', rf'\g<1>{values["pitch"][2][0]}', text)

    if name == 'QuadraticNormal':
        additions = [targets_proof('normalPitch00', 'pitch', 0, 0, values['pitch'][0][0])]
        for j, n in enumerate(values['metric'][2]):
            i = 2-j
            label = f'normalMetric{i}{j}'
            additions.append(targets_proof(label, 'metric', i, j, n))
            text = re.sub(rf'(rw \[x₂{i}{j}_formula[^\]]+)\]', rf'\1, normalPitch00, {label}]', text)
        text = '\n\n'.join(additions) + '\n\n' + text
    return text.strip()


def result(trace):
    force = vector(trace['force'])
    return f'''theorem chartFour_actualForcing73 (j : Fin 3) :
    circularQuadraticCoefficientRows x y S d k t j = {force} j := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl
  · exact chartFour_scalarQuadraticFirst73
  · exact chartFour_scalarQuadraticSecond73
  · exact chartFour_scalarQuadraticThird73'''


def determinant(trace):
    first_k, first_t = trace['first']
    k, t = trace['amplitude']
    q = trace['Q']
    return f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem firstCurvature : circularLinearCoefficientRows x y S d 1 1 0 0 = {first_k} := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem firstTorsion : circularLinearCoefficientRows x y S d 1 0 1 0 = {first_t} := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem doubledCurvature (j : Fin 3) :
    circularLinearCoefficientRows x y S d 2 1 0 j = {vector(trace['doubled_k'])} j := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem doubledTorsion (j : Fin 3) :
    circularLinearCoefficientRows x y S d 2 0 1 j = {vector(trace['doubled_t'])} j := by
  fin_cases j <;> decide +kernel

theorem chartFour_actualObstruction73 :
    LaurentPolynomial.eval₂ S d (circularCanonicalObstructionRaw x y) = {q} := by
  have hk : d.val^2*{first_t} = k := by decide +kernel
  have ht : -(d.val^2*{first_k}) = t := by decide +kernel
  simp only [circularCanonicalObstructionRaw_eval₂_coefficients,firstCurvature,firstTorsion,
    hk,ht,doubledCurvature,doubledTorsion,chartFour_actualForcing73]
  decide +kernel'''


def prepare(frequency, prime, output, trace_path, audits):
    frequency %= prime
    trace = json.loads(trace_path.read_text(encoding='utf-8')) if trace_path else scalar_trace(frequency, prime)
    cubic = cubic_trace()
    triples = {tuple(map(tuple, cubic[key])): trace['stages'][key] for key in TRACE_KEYS}
    ns = f'ChartFourD{frequency}{prime}'
    target = output / 'GarrenBoozer/Generic'
    target.mkdir(parents=True, exist_ok=True)
    previous = None
    def adapt(text):
        table_names = re.sub(r'(?<=[a-zA-Z_])73(?=\b|_)', str(prime), text)
        return table_names.replace('ZMod 73', f'ZMod {prime}').replace('Nat.Prime 73', f'Nat.Prime {prime}')

    for stage, names in stages.items():
        modules = ['ChartSevenCubicQuadraticStage73', 'CircularCoefficientTargetMap', 'DiskTermProducts', 'CubicDiskProducts']
        if previous:
            modules = [previous]
        header = '\n'.join('import GarrenBoozer.Generic.' + m for m in modules)
        intro = (f'namespace GarrenBoozer.Generic.{ns}\n\n'
                 'open DiskCoefficientEvaluation NearAxis Matrix LaurentPolynomial\n\n'
                 'private instance : Fact (Nat.Prime 73) := ⟨by decide⟩')
        if stage == 'Stage':
            intro = inputs(frequency, trace, ns)
        body = '\n\n'.join(template(name, trace, triples) for name in names)
        audit_names = {
            'Stage': ('chartFour_scalarQuadraticRows73_input','z₂20_checked','z₂11_checked','z₂02_checked'),
            'QuadraticShape': ('x₂20_checked','x₂11_checked','x₂02_checked','y₂11_checked','y₂02_checked','q₂_eq'),
            'QuadraticCurl': ('F₂10_checked','F₂01_checked','h₂_checked','chartFour_scalarQuadraticFirst73'),
            'CubicShape': ('z₃30_checked','z₃21_checked','z₃12_checked','z₃03_checked',
                           'x₃30_checked','x₃21_checked','x₃12_checked','x₃03_checked',
                           'y₃21_checked','y₃12_checked','y₃03_checked'),
            'Forcing': ('F₃20_checked','F₃11_checked','F₃02_checked','chartFour_actualForcing73'),
        }[stage]
        if stage == 'Forcing':
            body += '\n\n'+result(trace)
        audit = '\n'.join('#print axioms GarrenBoozer.Generic.'+ns+'.'+adapt(i) for i in audit_names) if audits else ''
        previous = f'{ns}{stage}'
        source = header+'\n\n'+adapt(intro)+'\n\n'+adapt(body)+f'\n\nend GarrenBoozer.Generic.{ns}\n\n'+audit
        (target / (previous + '.lean')).write_text(source.rstrip()+'\n', encoding='utf-8')
        print(previous)
    name = ns + 'Det'
    audit = f'#print axioms GarrenBoozer.Generic.{ns}.chartFour_actualObstruction73\n' if audits else ''
    tail = (f'namespace GarrenBoozer.Generic.{ns}\n\nopen Matrix\n\n'
            'private instance : Fact (Nat.Prime 73) := ⟨by decide⟩\n\n' + determinant(trace) +
            f'\n\nend GarrenBoozer.Generic.{ns}\n\n' + audit)
    (target / (name + '.lean')).write_text(f'import GarrenBoozer.Generic.{previous}\n\n' + adapt(tail).rstrip()+'\n', encoding='utf-8')
    print(name)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('frequency', type=int, help='The signed frequency in the chosen field.')
    cli.add_argument('--prime', type=int, choices=(73, 113), default=73)
    cli.add_argument('--out', required=True, type=Path, help='The root directory for the generated Lean sources.')
    cli.add_argument('--trace', type=Path, help='Read an existing JSON replay instead of recomputing it.')
    cli.add_argument('--no-audit', action='store_true', help='Omit the trailing #print axioms commands.')
    args = cli.parse_args()
    if not args.frequency % args.prime:
        cli.error('frequency must be nonzero modulo the chosen prime')
    prepare(args.frequency, args.prime, args.out, args.trace, not args.no_audit)
