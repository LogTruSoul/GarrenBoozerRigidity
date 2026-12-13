"""Independent Frenet-frame checks of the Landreman–Sengupta (2019) §5.1 fixture."""
import argparse
from importlib.metadata import version
from pathlib import Path

import numpy as np
import sympy as sp


HERE = Path(__file__).resolve().parent
REFERENCE = HERE / 'landreman_2019_s51.npz'
GRIDS = (31, 61, 121)
FIELDS = 'X1c X1s Y1c Y1s X20 X2s X2c Y20 Y2s Y2c Z20 Z2s Z2c sigma iota B20'.split()


def refresh_reference():
    from qsc import Qsc
    if version('qsc') != '0.1.3':
        raise RuntimeError('Fixture generator requires qsc==0.1.3')
    data = {}
    for n in GRIDS:
        s = Qsc.from_paper('r2 section 5.1', order='r2', nphi=n, sG=1, spsi=1)
        for key in FIELDS:
            data[f'{n}_{key}'] = getattr(s, key)
    reversed_flux = Qsc.from_paper('r2 section 5.1', order='r2', nphi=61, sG=1, spsi=-1)
    data['reversed_flux_iota'] = reversed_flux.iota
    np.savez_compressed(REFERENCE, **data)


def symbolic_checks():
    """Derive the sigma closure and |B| coefficients in positive G and flux conventions."""
    f = sp.Symbol('varphi')
    a, sigma = [sp.Function(name)(f) for name in ('a', 'sigma')]
    omega, L, tau, B0, I2 = sp.symbols('omega L tau B0 I2', nonzero=True)
    rotation = sp.Matrix([[0, -1], [1, 0]])
    shape = sp.Matrix([[a, 0], [sigma / a, 1 / a]])
    # Coefficients of the normal and binormal field-line tangent at O(r).
    w = shape.diff(f) + omega * shape * rotation + L * tau * rotation * shape
    one_form = shape.T * w - L * I2 / B0 * rotation
    curl = sp.factor(a**2 * (one_form[1, 0] - one_form[0, 1]))
    riccati = sigma.diff(f) + omega*(a**4 + 1 + sigma**2) + 2*L*a**2*(tau - I2/B0)
    assert sp.cancel(curl - riccati) == 0 and shape.det() == 1

    r, k, X1, X2, DZ2, Wsq, H2 = sp.symbols('r k X1 X2 DZ2 Wsq H2')
    # D=(partial_varphi+omega*partial_chi)x, (G+iota I)^2/B^2=D.D.
    Dsq = (L - r*L*k*X1 + r**2*(DZ2-L*k*X2))**2 + r**2*Wsq
    b1, b2 = sp.symbols('b1 b2')  # B/B0 = 1 + b1*r + b2*r^2
    identity = ((1+b1*r+b2*r**2)**2*Dsq - L**2*(1+H2*r**2)**2).expand()
    result1, = sp.solve(identity.coeff(r, 1), b1)
    result2, = sp.solve(identity.coeff(r, 2).subs(b1, result1), b2)
    assert result1 == k*X1
    assert sp.expand(result2 - (k*X2-DZ2/L + (k*X1)**2-Wsq/(2*L**2)+H2)) == 0

    # Project the transverse quadratic terms of the derived B2/B0 onto
    # (1,sin(2chi),cos(2chi)). A34--A36 give the following three contributions
    # after using B1/B0=k*X1. Terms linear in DZ2 and X2 project directly.
    xc,xs,qc,qs,vc,vs = sp.symbols('xc xs qc qs vc vs')
    C,S = sp.symbols('C S')
    qform = (k*(xc*C+xs*S))**2 - ((qc*C+qs*S)**2 + (vc*C+vs*S)**2)/(2*L**2)
    poly = sp.Poly(qform,C,S)
    cc,ss,cs = [poly.coeff_monomial(mon) for mon in (C**2,S**2,C*S)]
    projected = ((cc+ss)/2, cs/2, (cc-ss)/2)
    rhs = (k**2*(xc**2+xs**2)/2 - (qc**2+qs**2+vc**2+vs**2)/(4*L**2),
           k**2*xc*xs - (qc*qs+vc*vs)/(2*L**2),
           k**2*(xc**2-xs**2)/2 - (qc**2-qs**2+vc**2-vs**2)/(4*L**2))
    assert all(sp.expand(left-right) == 0 for left,right in zip(projected,rhs))

    # Radial covariant equation at r^1, beta0=0, yields Z2=-D|H1|^2/(4L).
    # Its three Fourier coefficients reproduce A27--A31 without requiring QS.
    V1,V2,V3 = [sp.Function(name)(f) for name in ('V1','V2','V3')]
    c,s = sp.symbols('cos2 sin2')
    normsq = (V1 + V2*s + V3*c)/2
    dchi = lambda h: 2*(c*h.diff(s)-s*h.diff(c))
    z2 = -(normsq.diff(f)+omega*dchi(normsq))/(4*L)
    published = -(V1.diff(f)+(V2.diff(f)-2*omega*V3)*s + (V3.diff(f)+2*omega*V2)*c)/(8*L)
    assert sp.expand(z2-published) == 0
    return str(riccati), str(result2)


def reference_axis(phi):
    """Direct Cartesian derivatives of the published axis, independent of pyQSC."""
    t = sp.Symbol('t', real=True)
    radius = 1 + sp.Rational(155, 1000)*sp.cos(2*t) + sp.Rational(102, 10000)*sp.cos(4*t)
    z = sp.Rational(154, 1000)*sp.sin(2*t) + sp.Rational(111, 10000)*sp.sin(4*t)
    curve = (radius*sp.cos(t), radius*sp.sin(t), z)
    jets = [np.array([sp.lambdify(t, sp.diff(x, t, j), 'numpy')(phi) for x in curve]).T
            for j in (1, 2, 3)]
    cross = np.cross(jets[0], jets[1])
    speed = np.linalg.norm(jets[0], axis=1)
    curvature = np.linalg.norm(cross, axis=1)/speed**3
    torsion = np.sum(cross*jets[2], axis=1)/np.sum(cross**2, axis=1)
    return speed, curvature, torsion


def evaluate(data, n):
    """Evaluate geometric equations on a different, dense grid in the two angles."""
    m, nt = 513, 19
    phi = np.pi*np.arange(m)/m  # one N_fp=2 field period, cylindrical angle
    chi = 2*np.pi*np.arange(nt)/nt
    speed,kappa,tau = reference_axis(phi)
    L = np.mean(speed)
    # Periodic interpolant from n source points; no interpolation package or QSC derivatives.
    modes = np.fft.fftfreq(n)*n
    evaluation = np.exp(2j*phi[:, None]*modes[None, :])/n
    def coefficient(name, derivative=0):
        spectrum = np.fft.fft(data[f'{n}_{name}'])
        values = (evaluation@(spectrum*(2j*modes)**derivative)).real
        return values*(L/speed if derivative else 1)

    def harmonic(order, axis, derivative=0):
        out = np.zeros((m, nt))
        if order == 2:
            out += coefficient(axis+'20', derivative)[:, None]
        for suffix, wave in (('c', np.cos), ('s', np.sin)):
            out += coefficient(f'{axis}{order}{suffix}', derivative)[:, None]*wave(order*chi)
        return out

    def dchi(v):
        return np.fft.ifft(np.fft.fft(v, axis=1)*(1j*np.fft.fftfreq(nt)*nt), axis=1).real
    def dot(a,b):
        return a[0]*b[0]+a[1]*b[1]
    def det(a,b):
        return a[0]*b[1]-a[1]*b[0]
    def norm(x):
        return float(np.max(np.abs(x)))

    iota = data[f'{n}_iota'].item()
    a = .64/kappa
    riccati = (coefficient('sigma', 1)+ iota*(1+a**4+coefficient('sigma')**2)
               +2*L*a*a*tau)
    H1,H2 = [np.array([harmonic(j, axis) for axis in 'XY']) for j in (1,2)]
    Z2 = harmonic(2,'Z')
    def W(j,H):
        normal = harmonic(j,'X',1) + iota*dchi(H[0]) - L*tau[:,None]*H[1]
        binormal = harmonic(j,'Y',1) + iota*dchi(H[1]) + L*tau[:,None]*H[0]
        if j == 2:
            normal += L*kappa[:,None]*Z2
        return np.stack((normal,binormal))
    w1,w2 = W(1,H1),W(2,H2)
    h1chi,h2chi = [np.array([dchi(h) for h in H]) for H in (H1,H2)]
    kX1 = kappa[:,None]*H1[0]
    area = det(H1,h1chi)
    j2 = 2*det(H2,h1chi)+det(H1,h2chi)+kX1
    z2eq = 2*L*Z2+dot(w1,H1)
    b2 = kappa[:,None]*H2[0] - (harmonic(2,'Z',1)+iota*dchi(Z2))/L + kX1**2-dot(w1,w1)/(2*L**2)
    target = coefficient('B20')[:, None] - .00322*np.cos(2*chi)
    # At the next radial degree, enforce that the as-yet unknown Z3 has commuting
    # r and chi derivatives. In vacuum beta=I=0, so the transverse covariant form vanishes.
    radial = 2*dot(w1,H2) + dot(w2,H1) - 2*L*kX1*Z2
    poloidal = dot(w1,h2chi) + dot(w2,h1chi) - L*kX1*dchi(Z2)
    closure = dchi(radial)-3*poloidal
    return dict(iota=iota, riccati=norm(riccati), first=max(norm(area-1),norm(kX1-.64*np.cos(chi))),
                z2=norm(z2eq), j2=norm(j2), b2=norm(b2-target), closure=norm(closure),
                b20_range=float(np.ptp(b2.mean(axis=1))), k_range=float(np.ptp(kappa)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh-reference', action='store_true')
    parser.add_argument('--output', type=Path, default=HERE.parent/'results'/'lower_orders.md')
    args = parser.parse_args()
    if args.refresh_reference:
        refresh_reference()
    riccati, b2 = symbolic_checks()
    with np.load(REFERENCE, allow_pickle=False) as data:
        rows = [evaluate(data,n) for n in GRIDS]
        reversed_iota = data['reversed_flux_iota'].item()
        assert abs(reversed_iota + rows[1]['iota']) < 1.e-12 and round(reversed_iota, 3) == .420
    keys = ('riccati','first','z2','j2','b2','closure')
    for k in keys:
        if not (rows[-1][k] < 2e-8 and rows[-1][k] < rows[0][k]):
            raise AssertionError(f'{k} fails resolution check: {[v[k] for v in rows]}')
    assert .4195 < abs(rows[-1]['iota']) < .4205
    assert rows[-1]['k_range'] > .1 and rows[-1]['b20_range'] > .01
    assert abs(rows[-1]['b20_range'] - rows[-2]['b20_range']) < 1.e-5
    table = ['| $N_\\phi$ | $\\iota_0$ | Riccati | area / $B_1$ | $Z_2$ | $J_2$ | $B_2$ | closure | range $B_{20}$ |',
             '|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for n,res in zip(GRIDS,rows):
        values = [str(n), f"{res['iota']:.10f}"] + [f'{res[k]:.3e}' for k in keys] + [f"{res['b20_range']:.9f}"]
        table.append('| '+' | '.join(values)+' |')
    report = r'''# Landreman–Sengupta §5.1 非轴对称基准

[符号验证特例] 取 $s_G=s_\psi=1$，$L=G_0/B_0$，$a=\bar\eta/\kappa$，$\omega=\iota_0-N$。令 $J$ 为截面正向转动 $90^\circ$ 的矩阵，$U=((a,0),(\sigma/a,1/a))$ 为一阶截面矩阵。Frenet 横向速度矩阵 $W=U'+\omega UJ+L\tau JU$。协变一形式的二维闭合条件由 $U^TW-L(I_2/B_0)J$ 的反对称部分给出，代码化简出 A26 的 QS 情形。将场线方向 $D$ 的长度平方同 $(G+\iota I)^2/B^2$ 逐阶配幂，得到 A22、A34–A36 的未投影表达。令 $D_0=\partial_\varphi+\omega\partial_\chi$，一阶截面向量为 $H_1$。径向协变方程给出 $Z_2=-D_0|H_1|^2/(4L)$（$\beta_0=0$），它的三个实谐波与 A27–A31 的符号差均为零。[论文附录 A](https://doi.org/10.1017/S0022377819000783)

[数值启发] 配置采用式 (5.1) 的两周期磁轴；$\bar\eta=0.64$，$B_0=1$，$B_{2c}=-0.00322$，$B_{2s}=I_2=p_2=0$，$\sigma(0)=0$。原文 §5.1 报告 $\iota_0=+0.420$；本报告保存 pyQSC 正磁通、正 $G_0$ 分支的有符号结果；单独反转 $s_\psi$ 在 61 点上得到 $+0.4204733518$，与所报的三位小数一致。该有符号对照不能从一个 $\iota_0$ 数值唯一反推原文的两个取向符号。$B_{20}$ 环向变化用独立重建的场强二阶系数的极向平均，单位为 T/m²。[配置和原数值](https://arxiv.org/abs/1908.10253)

`landreman_2019_s51.npz` 由官方 `qsc==0.1.3` 的 `from_paper('r2 section 5.1',order='r2')` 在三个分辨率上生成，含一、二阶截面系数、$\sigma,\iota,B_{20}$，无导数与残差。默认离线验证，使用 Cartesian 磁轴解析导数独立计算曲率、挠率和 $d\varphi/d\phi$。在单场周期的 513 个环向点、19 个极向点上由独立 Fourier 插值和微分计算表内最大绝对值。求解器与验证器共享参考形状；验证代码没有重新求解形状。各列按 $R_{00}=1$ m、$B_0=1$ T 归一化。最后三列依次检验场强、真空横向协变方程消去 $Z_3$ 后的闭合性，以及二阶准对称破缺。磁轴曲率变化也排除了圆轴。复算使用 `python code/lower_orders.py`。如需从头生成输入，应先安装固定版本，再加 `--refresh-reference`。官方 wheel SHA-256 为 `c1b1d3888c21e3a3bcc28e339261a54579488303ac2e7f195ff1ed42ab490ef4`。[PyPI 固定版本](https://pypi.org/project/qsc/0.1.3/)

'''+ '\n'.join(table)+'\n'
    args.output.write_text(report, encoding='utf-8')
    print('SymPy A26 Riccati and A22, A27–31, A34–36 coefficient checks: PASS')
    print('Riccati =',riccati,'= 0')
    print('B2/B0 =', b2, '(H2=(G2+iota0 I2)/G0, Wsq=|W1|^2)')
    print('\n'.join(table))
    print(f'sG=+1, reversed spsi=-1, Nphi=61: iota={reversed_iota:+.10f}; paper: +0.420.')
    print('Resolved variation of B20 rejects second-order QS on this reference axis.')


if __name__ == '__main__':
    main()
