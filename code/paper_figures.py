"""Reproduce the three manuscript figures from the circular symbols and frozen-grid archive.

Run python -B code/paper_figures.py from the project directory. The CSV files
preserve isolating intervals or the archived decimal strings used by the plots.
"""
import argparse
import csv
from decimal import Decimal, localcontext
import hashlib
import json
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, FuncFormatter
import numpy as np
import sympy as sp

from phase3_field import global_bound
from phase3_pressure import C, N, _quartic, negative_polynomial, negative_t

PROJECT = Path(__file__).resolve().parents[1]
FIGURES = PROJECT / "paper" / "figures"
COLORS = ("#184D67", "#B54D18", "#197968")
WIDE = 6.75  # inches
mpl.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 8.0, "axes.labelsize": 8.5,
    "mathtext.fontset": "dejavusans", "xtick.labelsize": 7.5, "ytick.labelsize": 7.5,
    "axes.linewidth": 0.65, "axes.spines.top": False, "axes.spines.right": False,
    "legend.frameon": False, "legend.fontsize": 7.5, "legend.handlelength": 1.8,
    "xtick.major.size": 3, "ytick.major.size": 3, "xtick.major.width": 0.65,
    "ytick.major.width": 0.65, "axes.labelpad": 3, "lines.linewidth": 1.15,
    "pdf.fonttype": 42, "pdf.compression": 9, "savefig.facecolor": "white",
})


def write_table(name, records):
    with (FIGURES / (name + ".csv")).open("w", encoding="utf-8", newline="") as out:
        writer = csv.DictWriter(out, list(records[0]))
        writer.writeheader()
        writer.writerows(records)


def finish(fig, name):
    """Check labeled artist extents before writing, without resizing the physical page."""
    fig.canvas.draw()
    bbox = fig.get_tightbbox(fig.canvas.get_renderer())
    if not (0 <= bbox.x0 < bbox.x1 <= fig.get_figwidth() and
            0 <= bbox.y0 < bbox.y1 <= fig.get_figheight()):
        raise ValueError(f"{name}: contents would extend beyond the PDF page: {bbox.bounds}")
    path = FIGURES / (name + ".pdf")
    fig.savefig(path, metadata={"Creator": "paper_figures.py", "CreationDate": None,
                                "ModDate": None})
    print(f"{path.name}  {fig.get_figwidth():.2f} x {fig.get_figheight():.2f} in, {path.stat().st_size} bytes")
    plt.close(fig)


def title(ax, letter, label):
    ax.set_title(f"({letter})  {label}", loc="left", fontsize=8.5, fontweight="semibold", pad=5)


def weighted_terms(expr, weight):
    """Substitute c=y*m^weight, n=m² and factor m^degree. Keys are powers of x=1/m."""
    terms = sp.Poly(expr, C, N).terms()
    deg = max(weight*i + 2*j for (i,j), coef in terms)
    return deg, [(deg-weight*i-2*j, i, coef) for (i,j),coef in terms]


def multiply_series(a, b, order):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(order+1)]


def series_value(terms, y, order):
    """Coefficient of x^order in sum coef*x^k*y(x)^i (truncated convolution)."""
    y = list(y) + [0]*(order+1-len(y))
    powers = [[1] + [0]*order]
    for _ in range(max(i for k,i,coef in terms)):
        powers.append(multiply_series(powers[-1], y, order))
    return sum(coef*powers[i][order-k] for k,i,coef in terms if k <= order)


def asymptotic_cost(num, den):
    """Exact implicit-function expansion at each of the four real roots at infinity."""
    data = []
    for weight, leads in [(1, [-sp.Rational(1,4), sp.Rational(1,4)]),
                          (2, [(-1-sp.sqrt(7))/12, (-1+sp.sqrt(7))/12])]:
        (dp, pp), (dn, nn), (dd, qq) = [
            weighted_terms(f, weight) for f in (_quartic(C,N), num, den)]
        for lead in leads:
            assert sp.simplify(series_value(pp, [lead], 0)) == 0
            deriv = sp.simplify(sum(coef*i*lead**(i-1) for k,i,coef in pp if k == 0 and i))
            assert deriv != 0
            vals = {}
            y = [lead]
            for order in range(24):
                if order:
                    y.append(sp.simplify(-series_value(pp,y,order)/deriv))
                    assert sp.simplify(series_value(pp,y,order)) == 0
                for key, poly, deg in (("num",nn,dn), ("den",qq,dd)):
                    if key not in vals:
                        coeff = sp.simplify(series_value(poly, y, order))
                        if coeff:
                            vals[key] = (deg-order, coeff)
                if len(vals) == 2:
                    break
            if len(vals) != 2:
                raise AssertionError("insufficient expansion order")
            (deg_n, nl), (deg_d, dl) = vals["num"], vals["den"]
            exponent = sp.Rational(deg_n-deg_d, 2)
            unit = sp.sqrt(sp.factor(sp.radsimp(nl/dl)))
            assert unit.is_positive
            # A=-(2/21)(84c+63n+79), B=(2/7)(84c+43);
            # C_F/C_unit=1+|A/(mB)|². For c~lead*m this tends to 2.
            ratio = 1+1/(16*lead**2) if weight == 1 else sp.Integer(1)
            print(f"c~({lead})m^{weight}: C_unit~({unit})m^{exponent}; C_F/C_unit->{ratio}")
            data.append(dict(axis_power=weight,axis_lead=str(lead),
                             numerator_power=deg_n,denominator_power=deg_d,
                             cost_power=str(exponent),unit_lead=str(unit),
                             radial_over_unit_lead=str(ratio)))
    return data


def resonance_data(modes=range(2,25)):
    n, num, den = global_bound()
    asym = asymptotic_cost(num, den)
    write_table("fig1_asymptotics", asym)
    rows = []
    for mode in modes:
        poly = negative_polynomial(mode)
        intervals = poly.intervals(eps=sp.Rational(1,10**60))
        assert all(mult==1 for _,mult in intervals) and len(intervals)==(2 if mode < 7 else 4)
        num_m, den_m = [sp.Poly(f.subs(n,mode**2),C) for f in (num,den)]
        # Use the quartic relation to limit the complexity of exact sign comparisons.
        unit_sq = (num_m*den_m.invert(poly)).rem(poly)
        A = sp.Poly(-2*(84*C+63*mode**2+79)/21,C,domain=sp.QQ)
        B = sp.Poly(2*(84*C+43)/7,C,domain=sp.QQ)
        size_sq = sp.Poly(1,C,domain=sp.QQ) + (A*(mode*B).invert(poly)).rem(poly)**2
        radial_sq = (unit_sq*size_sq**2).rem(poly)
        for rank, ((lo,hi),_) in enumerate(intervals, 1):
            midpoint = (lo+hi)/2
            def cost_interval(cost_sq):
                val=sp.sqrt(cost_sq.eval(midpoint)).evalf(48)
                # A rational enclosure with at least 12 significant decimal digits.
                e=int(sp.floor(sp.log(val,10)))-12
                spacing=sp.Integer(10)**e
                lower=sp.floor(val/spacing)*spacing; upper=lower+spacing
                for bound,sign in ((lower,1),(upper,-1)):
                    diff=cost_sq-bound**2
                    assert diff.count_roots(lo,hi)==0 and sp.sign(diff.eval(midpoint))==sign
                return str(lower),str(upper),float(val)
            cfl,cfh,cf = cost_interval(radial_sq)
            cul,cuh,cu = cost_interval(unit_sq)
            assert cf >= cu and cu > 0
            if mode >= 3:
                assert cu > 116
            rows.append(dict(m=mode,root_rank=rank,c_lo=str(lo),c_hi=str(hi),
                             c=float(midpoint),t=float(negative_t(mode,midpoint)),
                             C_unit_lo=cul,C_unit_hi=cuh,C_unit=cu,
                             C_F_lo=cfl,C_F_hi=cfh,C_F=cf))
    assert min(rows,key=lambda r:r["C_unit"])["root_rank"]==2
    assert min(rows,key=lambda r:r["C_F"])["root_rank"]==1
    assert all(24.669679<r["C_unit"]<24.669680 for r in rows if r["m"]==2 and r["root_rank"]==2)
    assert all(115.547260<r["C_F"]<115.547261 for r in rows if r["m"]==2 and r["root_rank"]==1)
    write_table("fig1_resonant_costs", rows)
    return rows,asym


def log_modes(ax):
    ax.set_xscale("log")
    ticks = [2, 4, 8, 16, 24]
    ax.set_xticks(ticks, labels=ticks)
    ax.set_xlim(1.83, 26)
    ax.tick_params(axis="x", which="minor", labelbottom=False)
    ax.set_xlabel(r"Toroidal mode $|m|$")


def data_only():
    path = FIGURES / "fig1_resonant_costs.csv"
    with path.open(encoding="utf-8") as f:
        return [{**r, "m":int(r["m"]), "root_rank":int(r["root_rank"]),
                 **{k:float(r[k]) for k in ("c","C_F","C_unit")}}
                for r in csv.DictReader(f)]


def fig1(rows):
    fig,(left,right) = plt.subplots(1,2,figsize=(WIDE,2.72))
    fig.subplots_adjust(left=.100, right=.973, bottom=.19, top=.89, wspace=.42)
    colors = [COLORS[0], COLORS[1]]
    families = [(1,0),(2,1),(3,1),(4,0)]  # two outer and two inner asymptotic branches
    for rank,family in families:
        branch = [r for r in rows if r["root_rank"]==rank]
        m = [r["m"] for r in branch]
        col = colors[family]
        left.plot(m,[r["c"] for r in branch], color=col, marker="o", markersize=2.2)
        for key,marker,style in (("C_unit","o","-"),("C_F","o","--")):
            right.plot(m,[r[key] for r in branch], color=col, ls=style, marker=marker,
                       mfc=col if key=="C_unit" else "white", mec=col, mew=.65,
                       alpha=1 if key=="C_unit" else .90, markersize=2.6, linewidth=.8,
                       zorder=3 if key=="C_unit" else 2)
    left.set_yscale("symlog",linthresh=1,linscale=.70)
    ticks = [-100,-10,-1,0,1,10,100]
    left.set_yticks(ticks, labels=[str(i).replace("-","−") for i in ticks])
    left.set_xlim(1,25); left.set_xticks([2,7,12,18,24])
    left.set_xlabel(r"Toroidal mode $|m|$"); left.set_ylabel(r"Resonant $c=B_{2c}$")
    left.axhline(0,color=".82",zorder=0,linewidth=.7)
    title(left,"a","Real resonances")
    style1 = [Line2D([], [], color=colors[0], lw=1.4, label=r"$c\sim(-1\pm\sqrt{7})m^2/12$"),
              Line2D([], [], color=colors[1], lw=1.4, label=r"$c\sim\pm|m|/4$")]
    left.legend(handles=style1,loc="upper left",fontsize=6.7,handlelength=1.1,
                borderaxespad=.12,handletextpad=.35)
    right.set_yscale("log"); log_modes(right)
    right.set_ylim(6,6e11); right.set_yticks([1e1,1e4,1e7,1e10])
    right.set_ylabel(r"Minimum $+2m$ cubic-field cost")
    title(right,"b","Cost at each resonance")
    styles=[Line2D([],[],color=".18",marker="o",markersize=3,linewidth=.9,label=r"$C_{\rm unit}$"),
            Line2D([],[],color=".18",linestyle="--",marker="o",mfc="white",
                   markersize=3,linewidth=.9,label=r"$C_F$")]
    right.legend(handles=styles,loc="upper left",fontsize=7)
    for key,symbol,ypos in (("C_F",r"C_F",.16),("C_unit",r"C_{\rm unit}",.06)):
        r=min(rows,key=lambda q:q[key])
        label=rf"$\min\,{symbol} \approx {r[key]:.2f}$"
        right.annotate(label,xy=(r["m"],r[key]),xycoords="data",
                       xytext=(.35,ypos),textcoords="axes fraction",va="center",
                       ha="left",fontsize=6.9,color=".17",
                       arrowprops=dict(arrowstyle="-",color=".34",linewidth=.65,
                                       shrinkA=2,shrinkB=2))
    finish(fig,"fig1_resonant_costs")


def fig2(rows):
    modes=np.arange(2,25)
    curves=[]
    for m in modes:
        s=int(m)**2
        # Independent evaluation of the three Maxwell constraint rows' dual Gram.
        gram=np.array([[4.,0,14],[0,34,0],[14,0,83]])
        radial=(s-1)*np.array([1,0,-s]); vertical=(s-1)*np.array([0,-s,0])
        A=(s-1)**2*(4*s**2+28*s+83)/136
        B=s**2*(s-1)**2/34
        assert np.isclose(radial @ np.linalg.solve(gram,radial),A,rtol=1e-14)
        assert np.isclose(vertical @ np.linalg.solve(gram,vertical),B,rtol=1e-14)
        curves.append({"m":m,"quadratic_radial":(s-1)/2,
                       "cubic_vertical_at_zero_quadratic":s*(s-1)/np.sqrt(32),
                       "joint_radial":np.sqrt(A),"joint_vertical":np.sqrt(B)})
    write_table("fig2_vacuum_bounds",curves)
    alpha=np.geomspace(.001,.1,33)
    pressure=min(r["C_unit"] for r in rows if r["m"]==2)
    vacuum=curves[0]["cubic_vertical_at_zero_quadratic"]
    comparison=[dict(positive_input_norm=v, vacuum_m2_output2_cubic=vacuum*v,
                     pressure_m2_output4_cubic=pressure*v*v) for v in alpha]
    write_table("fig2_amplitude_orders",comparison)
    fig,axs=plt.subplots(1,3,figsize=(WIDE,2.60))
    fig.subplots_adjust(left=.077,right=.982,bottom=.20,top=.88,wspace=.47)
    for ax in axs[:2]:
        log_modes(ax);ax.set_yscale("log")
        ax.set_ylim(.95,1.2e5);ax.set_yticks([1,100,1e4])
    for ax,keys,labels in [
            (axs[0],("quadratic_radial","cubic_vertical_at_zero_quadratic"),
             (r"$g_2$, radial",r"$g_3$, vertical")),
            (axs[1],("joint_radial","joint_vertical"),("Radial input","Vertical input"))]:
        for i,(key,label) in enumerate(zip(keys,labels)):
            ax.plot(modes,[r[key] for r in curves],color=COLORS[i],
                    ls="-" if i==0 else "--",lw=1.4,label=label,
                    marker="o" if i==0 else "s",markevery=[0,2,6,14,22],ms=2.6,
                    mfc=COLORS[i] if i==0 else "white",mew=.65)
        ax.legend(loc="upper left",fontsize=6.65,borderaxespad=.10,
                  handlelength=1.1,handletextpad=.35)
    axs[0].set_ylabel("Poloidal RMS coefficient")
    title(axs[0],"a","Single-order vacuum")
    title(axs[1],"b","Joint vacuum optimum")
    right=axs[2]
    right.loglog(alpha,vacuum*alpha,color=COLORS[0],label=r"Vacuum $+2$, $\propto\alpha$")
    right.loglog(alpha,pressure*alpha**2,color=COLORS[1],ls="--",label=r"Pressure $+4$, $\propto\alpha^2$")
    right.set_xticks([1e-3,1e-2,1e-1])
    right.set_yticks([1e-5,1e-3,1e-1]);right.set_ylim(8e-6,.6)
    right.set_xlabel(r"Positive-mode amplitude $\alpha$")
    right.legend(loc="upper left",fontsize=6.65,borderaxespad=.10,
                 handlelength=1.1,handletextpad=.35)
    title(right,"c",r"Cubic jet at $m=2$")
    finish(fig,"fig2_vacuum_vs_pressure")


def precision_data():
    archive=json.loads((PROJECT/"results"/"phase2_precision.json").read_text())
    digest=hashlib.sha256((PROJECT/"results"/"phase2_search.json").read_bytes()).hexdigest()
    assert digest==archive["input_sha256"]
    keys=("riccati","O2","O3_u2","O3_v2")
    rows=[]
    for case in archive["cases"]:
        group=case["samples"]
        assert sorted((x["dps"],x["n"]) for x in group)==[
            (45,n) for n in (32,55,64,128,256,512,1024)]+[(70,1024)]
        fine,deep=next(s for s in group if (s["n"],s["dps"])==(1024,45)),group[-1]
        with localcontext() as ctx:
            ctx.prec=85
            error=max(abs(Decimal(fine[k][v])-Decimal(deep[k][v]))
                      for k in keys for v in ("max","rms"))
            assert abs(error/Decimal(case["max_precision_shift"])-1) < Decimal("2e-9")
        print(f"Nfp={case['nfp']}: maximum 45/70 digit absolute change over 8 fine-grid summaries = {error:.5E}")
        for sample in group:
            rows.append(dict(nfp=case["nfp"],n=sample["n"],dps=sample["dps"],
                             **{f"{k}_{v}":sample[k][v] for k in keys for v in ("max","rms")}))
    write_table("fig3_multiprecision_convergence",rows)
    return rows


def fig3():
    rows=precision_data()
    fig,axs=plt.subplots(1,3,figsize=(WIDE,2.53),sharey=True)
    fig.subplots_adjust(left=.085,right=.98,bottom=.34,top=.88,wspace=.18)
    fields=[("O3_u2_max",COLORS[0],r"$E_d$"),("O3_v2_max",COLORS[1],r"$E_a$"),
            ("O2_max",COLORS[2],r"$E_2$")]
    for j,(ax,period) in enumerate(zip(axs,(2,3,4))):
        group=[r for r in rows if r["nfp"]==period]
        standard=[r for r in group if r["dps"]==45]
        deep,=[r for r in group if r["dps"]==70]
        for key,col,label in fields:
            ax.plot([r["n"] for r in standard],[float(r[key]) for r in standard],
                    color=col,marker="o",ms=2.7,mew=0,lw=1.1)
            ax.plot(deep["n"],float(deep[key]),linestyle="none",mfc="none",
                    mec=".16",ms=5.4,mew=.75,marker="D")
        ax.set_xscale("log",base=2);ax.set_yscale("log")
        ax.set_xlim(27,1400);ax.set_ylim(1e-5,6e-2)
        ax.set_xticks([32,128,512,1024],labels=["32","128","512","1024"])
        ax.set_xlabel("Angular grid points")
        title(ax,"abc"[j],r"$N_{\rm fp}="+str(period)+"$")
    axs[0].set_ylabel("Grid maximum")
    handles=[Line2D([],[],color=col,ls="-",lw=1.3,label=lab) for _,col,lab in fields]
    handles.extend([Line2D([],[],ls="none",marker="o",color=".22",ms=3,label="45 digits"),
                    Line2D([],[],ls="none",marker="D",mfc="none",mec=".18",ms=4.7,label="70 digits")])
    fig.legend(handles=handles,loc="lower center",ncol=len(handles),bbox_to_anchor=(.52,.03),
               handlelength=1.3,columnspacing=1.9)
    finish(fig,"fig3_multiprecision_convergence")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-csv",action="store_true",help="reuse the exact resonance enclosures already archived")
    args=parser.parse_args()
    FIGURES.mkdir(exist_ok=True)
    rows=data_only() if args.from_csv else resonance_data()[0]
    fig1(rows);fig2(rows);fig3()


if __name__=="__main__":
    main()
