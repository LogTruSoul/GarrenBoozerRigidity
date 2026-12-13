"""Split the mixed cubic curl certificate into its two covariant coefficients."""

import argparse
from pathlib import Path

from generate_chart_four_scopes import coordinate_value
from replay_chart_six_coordinates import factor_trace


OPTIONS = 'set_option maxRecDepth 8192 in\nset_option maxHeartbeats 1000000 in\n'


def amplitude(coordinates):
    return '⟨' + ', '.join(map(coordinate_value, coordinates)) + '⟩'


def split(source, trace=None):
    if 'private theorem C₂₁_checked' in source:
        raise ValueError('the mixed curl certificate was already split')
    position = source.index('theorem F₃11_checked')
    start = source.rindex(OPTIONS, 0, position)
    end = source.index(OPTIONS, position)
    statement, _, tactics = source[position:end].partition(' := by\n')
    simplifier = tactics[tactics.index('  simp only ['):].strip('\n')
    if trace is None:
        trace = factor_trace(113, 'modulus', 7, raw_cubic=True)
    covariants = trace.get('raw_cubic_covariants')
    if covariants is None:
        covariants = factor_trace(113, 'modulus', 7, raw_cubic=True)['raw_cubic_covariants']
    c = covariants['C_21']
    a = covariants['A_12']
    mixed_curl = [[(2 * (x - y)) % 113 for x, y in zip(p, q)] for p, q in zip(c, a)]
    if mixed_curl != trace['stages']['F3_11']:
        raise ValueError('covariant values do not reconstruct the curl data')
    certificates = (
        f'{OPTIONS}private theorem C₂₁_checked : C₂₁ = {amplitude(c)} := by\n{simplifier}\n\n',
        f'{OPTIONS}private theorem A₁₂_checked : A₁₂ = {amplitude(a)} := by\n{simplifier}\n\n',
        f'{OPTIONS}{statement} := by\n'
        '  rw [F₃_formulas.2.1, C₂₁_checked, A₁₂_checked]\n'
        '  ext k <;> fin_cases k <;> decide +kernel\n\n',
    )
    return source[:start] + ''.join(certificates) + source[end:]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    result = split(args.input.read_text(encoding='utf-8'))
    args.output.write_text(result, encoding='utf-8', newline='\n')
