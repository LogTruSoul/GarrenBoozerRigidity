"""Sequentially audit the exact certificates and replay the frozen 24-sample table.

Run the default full multiprecision workload on a server. --phase1 retains
the earlier coefficient/log/notes generator. The default keeps both archived
JSON files intact and writes results/reproduce_summary.txt atomically.
"""
import argparse
from decimal import Decimal, InvalidOperation, localcontext
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import os
import platform
import resource
import subprocess
import sys
import tempfile
from time import monotonic


ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
APPENDIX = "<!-- BEGIN GENERATED PHASE 1 -->"
END = "<!-- END GENERATED PHASE 1 -->"


def write(path, content):
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, encoding="utf-8", delete=False) as f:
        f.write(content)
        tmp = Path(f.name)
    tmp.replace(path)


def execute(script):
    cmd = [sys.executable, "-B", f"code/{script}"]
    env = dict(os.environ, PYTHONHASHSEED="0", OPENBLAS_NUM_THREADS="1",
               OMP_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1")
    run = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    if run.returncode:
        sys.stderr.write(run.stdout)
        raise SystemExit(run.returncode)
    return run.stdout


def phase1():
    RESULTS.mkdir(exist_ok=True)
    packages = ["sympy", "mpmath", "numpy", "scipy"]
    outputs = [f"Python {platform.python_version()} ({platform.system()} {platform.machine()})",
               ", ".join(f"{p} {version(p)}" for p in packages)]
    coefficients = execute("derive_qs.py")
    outputs.append(f"$ {sys.executable} -B code/derive_qs.py > results/coefficients.txt")
    for script in ("lower_orders.py", "shoot_sigma.py", "obstruction.py", "check_cubic.py", "finite_radius.py"):
        output = execute(script)
        outputs.append(f"$ {sys.executable} -B code/{script}\n{output.rstrip()}")
    outputs.append("Phase 1 verification passed.")
    log = "\n\n".join(outputs) + "\n"
    notes_path = ROOT / "notes.md"
    notes = notes_path.read_text(encoding="utf-8") if notes_path.exists() else "# Generated diagnostics\n"
    start = notes.find(APPENDIX)
    stop = notes.find(END)
    if (start >= 0) != (stop >= 0) or (start >= 0 and stop < start):
        raise ValueError("incomplete generated-appendix markers in notes.md")
    appendix = (APPENDIX + "\n\n## 自动生成的逐系数推导\n\n下标依次为盘坐标中 "
                "$u,v$ 的幂。每行的环向导数都作用于此前定义的完整表达式。\n\n"
                "```text\n" + coefficients.rstrip() + "\n```\n\n"
                "## 真实终端输出\n\n```text\n" + log.rstrip() + "\n```\n\n" + END)
    if start < 0:
        notes = notes.rstrip() + "\n\n" + appendix + "\n"
    else:
        notes = notes[:start] + appendix + notes[stop+len(END):]
    write(RESULTS / "coefficients.txt", coefficients)
    write(RESULTS / "verification.log", log)
    write(notes_path, notes)
    print(log, end="")


FROZEN_SHA = "f4a157c4edc46902879fb728bdfcbc0ee7b75dcd6645b206e68c887189717ec4"
MEMORY_BYTES = 200_000_000
LABELS = ("riccati","O2","O3_u2","O3_v2")
EXPECTED_LEVELS = [(32,45),(55,45),(64,45),(128,45),(256,45),(512,45),(1024,45),(1024,70)]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rss_bytes(stats):
    return int(stats.ru_maxrss)*(1 if sys.platform=="darwin" else 1024)


def audited_child(arguments,work,log):
    cmd=[sys.executable,"-B","-u",*arguments]
    log.append("$ "+" ".join(cmd))
    print("Starting",arguments[0],flush=True)
    env=dict(os.environ,PYTHONHASHSEED="0",OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",
             VECLIB_MAXIMUM_THREADS="1",MKL_NUM_THREADS="1",NUMEXPR_NUM_THREADS="1")
    started=monotonic()
    # Each child program is single-process. wait4 reports its own OS peak
    # even if a stage finishes between polling samples.
    with (work/"child.log").open("w+") as stream:
        with subprocess.Popen(cmd,stdout=stream,stderr=subprocess.STDOUT,cwd=ROOT,env=env) as proc:
            _,status,stats=os.wait4(proc.pid,0)
            proc.returncode=os.waitstatus_to_exitcode(status)
        stream.seek(0)
        output=stream.read().rstrip()
    peak=rss_bytes(stats)
    log.extend((output,f"child exit={proc.returncode} wall={monotonic()-started:.3f}s peak_RSS={peak} bytes"))
    if proc.returncode:
        raise RuntimeError(f"{arguments[0]} exit={proc.returncode}\n{output[-1200:]}")
    if peak>=MEMORY_BYTES:
        raise MemoryError(f"child peak {peak} bytes")
    return peak


def compare_cache(reference,actual,log):
    if actual["input_sha256"]!=FROZEN_SHA or reference["input_sha256"]!=FROZEN_SHA:
        raise ValueError("frozen parameter/cached results fingerprint mismatch")
    if [c["nfp"] for c in actual["cases"]]!=[2,3,4]:
        raise ValueError("expected field periods 2,3,4")
    differences=[]
    def compare(a,b,path):
        if type(a) is not type(b):
            raise ValueError(f"type mismatch at {path}")
        if isinstance(a,dict):
            if a.keys()!=b.keys():
                raise ValueError(f"field mismatch at {path}")
            for k in a:
                compare(a[k],b[k],f"{path}/{k}")
        elif isinstance(a,list):
            if len(a)!=len(b):
                raise ValueError(f"length mismatch at {path}")
            for j,(x,y) in enumerate(zip(a,b)):
                compare(x,y,f"{path}/{j}")
        elif isinstance(a,str):
            try:
                x,y=Decimal(a),Decimal(b)
            except InvalidOperation:
                if a!=b:
                    raise ValueError(f"text mismatch at {path}")
                return
            if not x.is_finite() or not y.is_finite():
                raise ValueError(f"nonfinite result at {path}")
            # Relative agreement for resolved quantities. The absolute
            # allowances concern numerical zero and differences of rounded
            # estimates, not the tabulated O2/O3 sample magnitudes.
            atol=Decimal("1e-35")
            if "/circle/" in path:
                atol=Decimal("1e-58")
            elif path.endswith("max_precision_shift"):
                atol=Decimal("1e-24")
            delta=abs(x-y)
            allowance=atol+Decimal("1e-12")*abs(x)
            if delta>allowance:
                raise ValueError(f"{path}: cached {x}, observed {y}, error bound {allowance}")
            differences.append(delta)
        elif a!=b:
            raise ValueError(f"metadata mismatch at {path}")
    with localcontext() as ctx:
        ctx.prec=90
        compare(reference,actual,"")
        peak_relative=Decimal(0)
        for cached,current in zip(reference["cases"],actual["cases"]):
            levels=[(s["n"],s["dps"]) for s in current["samples"]]
            if levels!=EXPECTED_LEVELS:
                raise ValueError(f"incomplete convergence table for Nfp={current['nfp']}")
            for x,y in zip(cached["samples"],current["samples"]):
                for k in LABELS:
                    for stat in ("max","rms"):
                        old,new=Decimal(x[k][stat]),Decimal(y[k][stat])
                        if old:
                            peak_relative=max(peak_relative,abs(new-old)/abs(old))
        log.append(f"Checked {len(differences)} numerical fields, all metadata, 24 samples and 192 tabulated residual statistics.")
        log.append("Threshold |observed-cached| <= rtol*|cached|+atol; rtol=1e-12, atol=1e-35; "
                   "circle atol=1e-58, inter-precision shift atol=1e-24.")
        log.append(f"Observed maximum absolute difference across numerical fields={max(differences):g}; "
                   f"maximum relative difference across the 192 sampled residual statistics={peak_relative:g}.")


def reproduce():
    RESULTS.mkdir(exist_ok=True)
    summary=RESULTS/"reproduce_summary.txt"
    search,cache=RESULTS/"phase2_search.json",RESULTS/"phase2_precision.json"
    exact=ROOT/"code/verify_cmp_certificates.py"
    solver=ROOT/"code/phase2_precision.py"
    started=monotonic()
    log=[f"Run started {__import__('datetime').datetime.now().astimezone().isoformat(timespec='seconds')}",
         f"Host={platform.node()} OS={platform.system()} {platform.machine()} Python={platform.python_version()}",
         " ".join(f"{p}={version(p)}" for p in ("sympy","numpy","mpmath"))]
    peaks=[]
    try:
        for path in (exact,solver,search,cache):
            log.append(f"sha256 {path.relative_to(ROOT)} {digest(path)}")
        if digest(search)!=FROZEN_SHA:
            raise ValueError("parameter snapshot differs from the frozen input")
        with tempfile.TemporaryDirectory(prefix="qs-replay-") as temp:
            work=Path(temp)
            observed=work/"observed.json"
            peaks.append(audited_child(["code/verify_cmp_certificates.py"],work,log))
            peaks.append(audited_child(["code/phase2_precision.py","--search",str(search),
                                       "--output",str(observed)],work,log))
            log.append(f"sha256 fresh multiprecision JSON {digest(observed)}")
            compare_cache(json.loads(cache.read_text()),json.loads(observed.read_text()),log)
        parent_peak=rss_bytes(resource.getrusage(resource.RUSAGE_SELF))
        upper=parent_peak+max(peaks)
        log.append(f"Sequential processes; parent peak_RSS={parent_peak} bytes; child peaks={peaks} bytes; "
                   f"conservative simultaneous upper bound={upper} bytes (limit strictly below {MEMORY_BYTES}).")
        if upper>=MEMORY_BYTES:
            raise MemoryError("combined parent + child is outside the stated budget")
        log.append(f"PASS all exact and frozen numerical checks; wall={monotonic()-started:.3f}s")
    except Exception as exc:
        log.append(f"FAIL {type(exc).__name__}: {exc}")
        raise
    finally:
        write(summary,"\n".join(log)+"\n")
        print(log[-1],flush=True)
        print(f"Summary {summary}",flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase1","--phase1-only",action="store_true",
                        help="regenerate the original Phase 1 coefficient/log/notes appendix")
    args=parser.parse_args()
    if args.phase1:
        phase1()
    else:
        reproduce()


if __name__ == "__main__":
    main()
