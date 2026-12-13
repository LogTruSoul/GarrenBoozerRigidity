"""Multiprecision replay of frozen near-axis searches. Run from any directory.

Coordinates and signed equations match Phase 1. The numerical polynomial,
spectral and Frenet calculations here are independent of the JAX search.
The JSON decimals (including the coefficients of sigma) are held fixed.
"""
import argparse
import hashlib
import json
from pathlib import Path

import mpmath as mp
import numpy as np

RESULTS = Path(__file__).resolve().parent.parent / "results"
LABELS = ("riccati","O2","O3_u2","O3_v2")


def field(values):
    return np.array(list(values), dtype=object)


def decimal(value):
    # The unit test supplies exact rational strings. json.load(parse_float=str)
    # preserves the digits published in the optimization artifact.
    if isinstance(value, str) and "/" in value:
        a, b = value.split("/")
        return mp.mpf(a) / mp.mpf(b)
    return mp.mpf(value)


class FourierGrid:
    """Periodic mp derivative by radix-2 FFT or the odd-grid cotangent analogue."""

    def __init__(self, n):
        if n < 4 or (n & (n - 1) and n % 2 == 0):
            raise ValueError("grid must be odd or a power of two >= 4")
        self.n = n
        self.x = field(2*mp.pi*j/n for j in range(n))
        self.matrix = None
        if n % 2 == 1:
            # D[j,k] = (-1)^(j-k)/(2 sin(pi (j-k)/n)).
            row = [0]+[(-1)**j/(2*mp.sin(mp.pi*j/n)) for j in range(1,n)]
            self.matrix = np.array([[row[(j-k)%n] for k in range(n)] for j in range(n)],dtype=object)
            return
        m = n.bit_length() - 1
        self.permutation = [int(f"{j:0{m}b}"[::-1], 2) for j in range(n)]
        self.roots = [mp.exp(-2j*mp.pi*j/n) for j in range(n//2)]
        self.ik = [mp.j*(k if k < n//2 else k-n) for k in range(n)]
        self.ik[n//2] = 0

    def fft(self, data):
        y = [data[j] for j in self.permutation]
        width = 2
        while width <= self.n:
            half = width//2
            stride = self.n//width
            for start in range(0, self.n, width):
                for j in range(half):
                    left, right = start+j, start+j+half
                    t = self.roots[j*stride]*y[right]
                    y[left], y[right] = y[left]+t, y[left]-t
            width *= 2
        return y

    def derivative(self, y):
        if self.matrix is not None:
            return self.matrix @ (y-y[0])
        freq = self.fft(y)
        inverse = self.fft([mp.conj(a*b) for a, b in zip(self.ik, freq)])
        return field(mp.re(z)/self.n for z in inverse)


def axis(case, grid):
    nfp = int(case["nfp"])
    A, a2, z1, z2 = (decimal(case[k]) for k in ("A", "a2", "z1", "z2"))
    # Cylindrical basis vectors rotate once per geometric toroidal turn.
    speed, kappa, tau = [], [], []
    for x in grid.x:
        c1, s1, c2, s2 = mp.cos(x), mp.sin(x), mp.cos(2*x), mp.sin(2*x)
        R = 1 + A*c1 + a2*c2
        R1, Z1 = -nfp*(A*s1+2*a2*s2), nfp*(z1*c1+2*z2*c2)
        R2, Z2 = -nfp**2*(A*c1+4*a2*c2), -nfp**2*(z1*s1+4*z2*s2)
        R3, Z3 = nfp**3*(A*s1+8*a2*s2), -nfp**3*(z1*c1+8*z2*c2)
        v1, v2, v3 = (R1, R, Z1), (R2-R, 2*R1, Z2), (R3-3*R1, 3*R2-R, Z3)
        cross = [v1[(j+1)%3]*v2[(j+2)%3]-v1[(j+2)%3]*v2[(j+1)%3] for j in range(3)]
        q = mp.fdot(cross, cross)
        s = mp.sqrt(mp.fdot(v1, v1))
        speed.append(s)
        kappa.append(mp.sqrt(q)/s**3)
        tau.append(mp.fdot(cross, v3)/q)
    raw_length = mp.fsum(speed)/grid.n
    return (raw_length*field(kappa), raw_length*field(tau),
            nfp*raw_length/field(speed), raw_length)


# Bivariate Taylor polynomials, using ordinary monomial coefficients up to
# the exact degree needed for each operation. Scalars and sampled functions
# are combined on equal footing with only integer arithmetic constants.
def plus(*terms):
    out = {}
    for p in terms:
        for k, val in p.items():
            out[k] = out.get(k, 0)+val
    return out


def times(p, c):
    return {k: val*c for k, val in p.items()}


def product(a, b, limit):
    out = {}
    for (i,j), v in a.items():
        for (h,k), w in b.items():
            if i+j+h+k <= limit:
                idx = (i+h,j+k)
                out[idx] = out.get(idx, 0)+v*w
    return out


def transverse(p, dim):
    if dim == 0:
        return {(i-1,j): i*y for (i,j),y in p.items() if i}
    return {(i,j-1): j*y for (i,j),y in p.items() if j}


def rotate(p):
    return plus({(i+1,j-1): j*y for (i,j),y in p.items() if j},
                {(i-1,j+1): -i*y for (i,j),y in p.items() if i})


def degree(p, n):
    return {k:v for k,v in p.items() if sum(k) == n}


def dot(a, b, n):
    return plus(*(product(v,w,n) for v,w in zip(a,b)))


def stats(y):
    return (mp.sqrt(mp.fsum(z*z for z in y)/len(y)), max(map(abs,y)))


def replay(case, n, dps):
    with mp.workdps(dps):
        grid = FourierGrid(n)
        k, t, boozer_factor, Lraw = axis(case, grid)
        eta, w, i2, p2, shear = (decimal(case[j]) for j in ("eta","omega","I2","p2","iota2"))
        if abs(w) == 0 or any(m*w == mp.nint(m*w) for m in (1,2)):
            raise ValueError("resonance: nonresonant elimination is undefined")
        b2 = list(map(decimal,case["b2"]))
        b3 = list(map(decimal,case["b3"]))
        sig_coeff = list(map(decimal,case["sigma_sin"]))
        if n <= 2*len(sig_coeff):
            raise ValueError("input sigma contains a harmonic at or beyond Nyquist")
        sig = field(mp.fsum(c*mp.sin((j+1)*x) for j,c in enumerate(sig_coeff)) for x in grid.x)
        a = eta/k
        c, b = 1/a, sig/a
        cache = {}

        def d(y):
            if not isinstance(y,np.ndarray):
                return mp.mpf(0)
            idx = id(y)
            if idx not in cache:
                # Keep object alive to protect against reuse of its id.
                cache[idx] = (y,boozer_factor*grid.derivative(y))
            return cache[idx][1]

        ric = d(sig) + w*(1+sig**2+a**4) - 2*a**2*(i2-t)
        one = {(0,0):mp.mpf(1)}
        u, v = {(1,0):mp.mpf(1)}, {(0,1):mp.mpf(1)}
        q = {(2,0):mp.mpf(1),(0,2):mp.mpf(1)}
        # |B|=1+eta*u+B2+B3; H0=1, H2=−p2 from the mean MDE.
        rem = {(1,0):-eta, **{(2-j,j):-val for j,val in enumerate(b2)},
               **{(3-j,j):-val for j,val in enumerate(b3)}}
        square = product(rem,rem,3)
        invB = plus(one,rem,square,product(square,rem,3))
        HB = product(plus(one,times(q,-p2)),invB,3)
        T = product(HB,invB,3)
        beta_c = p2*b2[1]/w
        beta = {(0,1):-4*p2*eta/w,(2,0):beta_c,(0,2):-beta_c,
                (1,1):p2*(3*eta**2-2*(b2[0]-b2[2]))/w}
        TB = product(T,beta,3)
        I4 = decimal(case.get("I4",0))
        TI = product(T,plus(times(one,i2),times(q,I4)),3)
        wpoly = plus(times(one,w),times(q,shear))
        X, Y, Z = {(1,0):a}, {(1,0):b,(0,1):c}, {}

        def residual(tag, limit):
            xyz = (X,Y,Z)
            deriv = [{k:d(y) for k,y in p.items()} for p in xyz]
            e = (plus(deriv[0],times(Z,k),times(Y,-t)),
                 plus(deriv[1],times(X,t)),
                 plus(one,deriv[2],times(X,-k)))
            W = [plus(ej,product(wpoly,rotate(p),limit)) for ej,p in zip(e,xyz)]
            eu = [transverse(p,0) for p in xyz]
            ev = [transverse(p,1) for p in xyz]
            if tag == "AC":
                A = plus(dot(W,eu,limit),times(product(TB,u,limit),-1),product(TI,v,limit))
                C = plus(dot(W,ev,limit),times(product(TI,u,limit),-1),times(product(TB,v,limit),-1))
                return degree(A,limit), degree(C,limit)
            if tag == "S":
                return degree(plus(dot(W,W,limit),times(product(HB,HB,limit),-1)),limit)
            if tag != "J":
                raise ValueError(tag)
            cross = [plus(product(eu[(j+1)%3],ev[(j+2)%3],limit),
                          times(product(eu[(j+2)%3],ev[(j+1)%3],limit),-1)) for j in range(3)]
            return degree(plus(dot(cross,e,limit),times(T,-1)),limit)

        obs = []
        for order in (2,3):
            A, C = residual("AC", order-1)
            Z.update(times(plus(product(u,A,order),product(v,C,order)), -mp.mpf(1)/order))
            X.update(times(residual("S",order), 1/(2*k)))
            for (i,j), val in residual("J",order-1).items():
                Y[i,j+1] = -val/((j+1)*a)
            A, C = residual("AC",order)
            F = plus(transverse(C,0),times(transverse(A,1),-1))
            h = F[order-2,1]/(order*(order-1)*w*c)
            Y[order,0] = h
            obs.append(F[order-1,0]+order*(c*d(h)+(2*b*w-d(c))*h))
            if order == 3:
                obs.append(F[0,2])

        def fmt(z):
            return mp.nstr(z,min(dps-4,65))
        results = {"n":n, "dps":dps,"raw_axis_length_over_2pi":fmt(Lraw),
                   "min_kappa":fmt(min(k)), "abs_omega":fmt(abs(w)),
                   "min_abs_2c_omega":fmt(min(abs(2*w*c))),
                   "min_abs_6c_omega":fmt(min(abs(6*w*c))),
                   "dist_omega_to_Z":fmt(abs(w-mp.nint(w))),
                   "dist_2omega_to_Z":fmt(abs(2*w-mp.nint(2*w)))}
        for label, values in zip(LABELS,(ric,*obs)):
            rms, maximum = stats(values)
            results[label] = {"rms":fmt(rms),"max":fmt(maximum)}
        return results


def circle_test():
    with mp.workdps(70):
        case = dict(nfp=1,A=0,a2=0,z1=0,z2=0,eta=1,omega="1/3",I2="1/3",
                    p2="1/7",iota2="-71509/132300",sigma_sin=[],
                    b2=["-17/252","2/5","-101/252"],b3=["224681/132300",0,0,0])
        positive = replay(case,16,65)
        for k in ("riccati","O2","O3_u2","O3_v2"):
            assert decimal(positive[k]["max"]) < mp.mpf("1e-58"), (k,positive[k])
        negative = replay(dict(case,iota2=0,b3=[0]*4),16,65)
        for k, expected in zip(("O3_u2","O3_v2"),("367699/66150","27221/22050")):
            assert abs(decimal(negative[k]["max"])-decimal(expected)) < mp.mpf("1e-58")
        # Check the FFT sign and non-constant derivative independently of circle jets.
        errors = {}
        for nodes in (31,32):
            g = FourierGrid(nodes)
            y = field(mp.cos(3*x)+mp.sin(5*x) for x in g.x)
            actual = g.derivative(y)
            expected = field(-3*mp.sin(3*x)+5*mp.cos(5*x) for x in g.x)
            error = max(abs(actual-expected))
            assert error < mp.mpf("1e-65")
            errors[str(nodes)] = mp.nstr(error,12)
        return {"positive":positive,"negative":negative,"fourier_derivative_test_max":errors}


def markdown(out):
    def short(z):
        return f"{float(z):.7g}"
    lines = ["# 冻结参数的多精度复算", "",
             "[数值启发] 参数按输入 JSON 的十进制文本一次性读入。所有测试保持磁轴、剖面、场强和周期解的 Fourier 系数固定。根号、曲率、挠率、轴长积分、谱微分和横向 Taylor 系数运算均由 mpmath 完成。程序按原始雅可比、度量和协变一形式重建横向系数，与搜索共享方程及规范，数值实现独立。", "",
             f"输入 SHA-256 为 `{out['input_sha256']}`。RMS 对均匀几何角取平均，最大值取自所列网格。", "",
             "在课题 03 目录执行 `python -B code/phase2_precision.py` 可从冻结搜索文件重新生成本表及 JSON。", "",
             "| 场周期 | 网格 | 十进制位 | Riccati 最大值 | O₂ 最大值 | O₃ᵤᵤ 最大值 | O₃ᵥᵥ 最大值 |",
             "|---:|---:|---:|---:|---:|---:|---:|"]
    for case in out['cases']:
        for r in case['samples']:
            entries = [str(case["nfp"]),str(r["n"]),str(r["dps"]),*[short(r[k]["max"]) for k in LABELS]]
            lines.append("| "+" | ".join(entries)+" |")
    lines.extend(["", "## 精度、共振与基准", "",
                  "表中 Δₚ 是最细网格上两个算术精度得到的八项 RMS 和最大值的最大绝对差。Δⱼ 是在搜索验证同一角网格上，复算和 float64 搜索验证这八项统计量的最大绝对差。d₁ 和 d₂ 分别为 ω 和 2ω 到最近整数的距离。", "",
                  "| 场周期 | Δₚ | Δⱼ | d₁ | d₂ |", "|---:|---:|---:|---:|---:|"])
    for case in out["cases"]:
        r = case['samples'][-1]
        lines.append(f"| {case['nfp']} | {short(case['max_precision_shift'])} | "
                     f"{short(case['max_abs_delta_jax_reference_grid'])} | "
                     f"{short(r['dist_omega_to_Z'])} | {short(r['dist_2omega_to_Z'])} |")
    best = out["circle"]["positive"]
    max_circle = max(float(best[k]["max"]) for k in LABELS)
    lines.extend(["", "三阶两个分量在相同算术精度下、最细两组网格间的相对变化（逐分量计算，取较大值，分母用最细网格）如下。", "",
                  "| 场周期 | 网格 | 网格最大值的相对变化 | RMS 的相对变化 |", "|---:|---:|---:|---:|"])
    for case in out["cases"]:
        h=case["cubic_refinement"]
        lines.append(f"| {case['nfp']} | {h['grids'][0]} → {h['grids'][1]} | {short(h['max'])} | {short(h['rms'])} |")
    lines.extend(["",f"圆轴有限压强正对照的四项网格残差均小于 $10^{{-58}}$（本次最大值 {max_circle:.3g}）。"
                  "将三阶场强与磁剪切同时置零的负对照复现了三阶分量的绝对值 367699/66150 和 27221/22050。"
                  "奇数与偶数网格另以解析三角函数验证谱微分符号及归一化。", "",
                  "四阶相容性需要额外的场强、磁面和周期可解数据。本表只检验一至三阶；二阶未满足时，所列三阶量是对同一冻结数据的条件残差。完整 RMS、输入指纹与更多有效位见同名 JSON。",""])
    return "\n".join(lines)


def cubic_refinement(samples):
    finest = samples[-1]["n"]
    prior = [r for r in samples if r["n"] < finest][-1]
    fine = next(r for r in samples if r["n"]==finest and r["dps"]==prior["dps"])
    result = {"grids":[prior["n"],finest],"dps":prior["dps"]}
    for metric in ("max","rms"):
        differences = [abs(decimal(fine[k][metric])-decimal(prior[k][metric]))
                       / abs(decimal(fine[k][metric])) for k in LABELS[2:] if decimal(fine[k][metric]) != 0]
        result[metric] = mp.nstr(max(differences,default=0),10)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search",type=Path,default=RESULTS/"phase2_search.json")
    parser.add_argument("--circle-only",action="store_true")
    parser.add_argument("--grids",type=int,nargs="+",default=[32,64,128,256,512,1024])
    parser.add_argument("--dps",type=int,nargs="+",default=[45,70])
    parser.add_argument("--output",type=Path,default=RESULTS/"phase2_precision.json")
    args = parser.parse_args()
    circle = circle_test()
    print("Circle exact positive and negative checks, periodic FFT derivative: PASS.",flush=True)
    if args.circle_only:
        return
    raw = args.search.read_bytes()
    data = json.loads(raw,parse_float=str)
    out = {"input_sha256":hashlib.sha256(raw).hexdigest(),
           "method":"mpmath FFT on the cylindrical angle, independently rebuilt Frenet and disk residuals",
           "averaging":"unweighted geometric angle x=Nfp*t; max on grid",
           "circle":circle, "cases":[]}
    grids = sorted(set(args.grids) | {data["validation_grid"]})
    if len(grids) < 2 or len(set(args.dps)) < 2:
        parser.error("grid and precision comparisons each require at least two distinct levels")
    for index,case in enumerate(data["cases"]):
        record = {"case_index":index,"nfp":case["nfp"],"samples":[]}
        for j,n in enumerate(grids):
            for dps in (args.dps if j == len(grids)-1 else args.dps[:1]):
                values = replay(case,n,dps)
                record["samples"].append(values)
                brief = " ".join(f"{k}={float(values[k]['max']):.8e}"
                                 for k in ("riccati","O2","O3_u2","O3_v2"))
                print(f"case={index} Nfp={case['nfp']} n={n} dps={dps} {brief}",flush=True)
        high = record["samples"][-1]
        other = [row for row in record["samples"] if row["n"]==high["n"] and row["dps"]!=high["dps"]]
        ref = next(row for row in record["samples"] if row["n"] == data["validation_grid"])
        with mp.workdps(max(args.dps)+8):
            shift = max((abs(decimal(high[k][m])-decimal(r[k][m])) for r in other
                         for k in LABELS for m in ("max","rms")),default=mp.nan)
            delta = max(abs(decimal(val)-decimal(ref[k][tag])) for tag,source in
                        (("max","linf"),("rms","rms")) for k,val in zip(LABELS,case["validation"][source]))
            record["max_precision_shift"] = mp.nstr(shift,10)
            record["max_abs_delta_jax_reference_grid"] = mp.nstr(delta,10)
            record["cubic_refinement"]=cubic_refinement(record["samples"])
        out["cases"].append(record)
    args.output.write_text(json.dumps(out,indent=2,ensure_ascii=False)+"\n")
    args.output.with_suffix(".md").write_text(markdown(out))


if __name__ == "__main__":
    main()
