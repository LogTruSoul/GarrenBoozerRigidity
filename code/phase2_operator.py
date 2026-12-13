"""Differentiable Phase 1 obstructions on a nonresonant axis, B0=1, N=0.

The numerical program is compiled from the staged SymPy equations in derive_qs.
No collocation, filtering, Fourier truncation or residual weighting is implicit.
The supplied dphi acts on one periodic profile, in the Boozer toroidal angle.
Length means dℓ/dφ (axis perimeter divided by 2π). Entries in b2 and b3 are
monomial coefficients in increasing power of v. O3 is a compatibility test
only on the common zero set of the Riccati and second-order residuals.
"""
from functools import lru_cache

import sympy as sp
from sympy.core.function import AppliedUndef
from sympy.printing.pycode import PythonCodePrinter

from derive_qs import build_qs
from near_axis import Profiles, phi


@lru_cache(maxsize=1)
def symbolic_program():
    length = sp.Symbol('length', positive=True)
    eta = sp.Symbol('eta', nonzero=True)
    omega,iota2,I2,I4,p2,p4 = sp.symbols('omega iota2 I2 I4 p2 p4')
    kappa,tau,sigma = [sp.Function(x)(phi) for x in ('kappa','tau','sigma')]
    b2 = sp.symbols('b2_0:3')
    b3 = sp.symbols('b3_0:4')
    definitions = []

    def record(label, poly, order):
        named = {}
        for (i,j), value in sorted(poly.items(),reverse=True):
            if value == 0:
                continue
            name = sp.Function(f'{label}_{i}{j}')(phi)
            named[i,j] = name
            definitions.append((name, value))
        return named

    f = Profiles(length,kappa,tau,1,omega,I2=I2,I4=I4,iota2=iota2,p2=p2,p4=p4)
    out = build_qs(f,eta,sigma,b2,b3,record)
    rows = (out['riccati'], *out[2]['obstruction'], *out[3]['obstruction'])
    return tuple(definitions), rows


class _ExactRatioPrinter(PythonCodePrinter):
    def _print_Rational(self, value):
        return f'ratio({value.p}, {value.q})'

    def _print_Pow(self, expr):
        # The Phase 1 expressions are rational in their inputs. Keeping
        # reciprocal terms as powers avoids introducing host float literals.
        if not expr.exp.is_Integer:
            raise ValueError(f'noninteger exponent in the symbolic program: {expr}')
        return f'({self._print(expr.base)}) ** ({expr.exp})'


@lru_cache(maxsize=1)
def _compiled_kernel():
    definitions, residuals = symbolic_program()
    rows = [(f.func.__name__,expr) for f,expr in definitions]
    output_names = ['riccati','O2','O3a','O3b']
    rows.extend(zip(output_names,residuals))
    printer = _ExactRatioPrinter()
    statements = ['def kernel(kappa,tau,sigma,dphi,*,length,eta,omega,iota2,I2,p2,b2,b3,I4,p4,stack):',
                  '    unit = (kappa[0]*0 + 1)',
                  '    length,eta,omega,iota2,I2,I4,p2,p4 = (unit*x for x in (length,eta,omega,iota2,I2,I4,p2,p4))',
                  '    b2_0, b2_1, b2_2 = (unit*x for x in b2)',
                  '    b3_0, b3_1, b3_2, b3_3 = (unit*x for x in b3)',
                  '    def ratio(p,q): return (unit*p)/q']
    cached_derivatives = set()
    for name, expr in rows:
        substitution = {f:sp.Symbol(f.func.__name__) for f in expr.atoms(AppliedUndef)}
        for deriv in sorted(expr.atoms(sp.Derivative),key=sp.default_sort_key):
            f = deriv.expr
            if not isinstance(f,AppliedUndef) or any(v != phi for v in deriv.variables):
                raise ValueError(f'unexpected derivative in symbolic program: {deriv}')
            base = f.func.__name__
            for order in range(1,len(deriv.variables)+1):
                prev = base if order == 1 else f'd{order-1}_{base}'
                key = f'd{order}_{base}'
                if key not in cached_derivatives:
                    statements.append(f'    {key} = dphi({prev} + 0*kappa)')
                    cached_derivatives.add(key)
            substitution[deriv] = sp.Symbol(key)
        # CSE is isolated to one stage: differentiation never commutes past a
        # collocation product as a side effect of an optimization pass.
        local, (value,) = sp.cse(expr.xreplace(substitution),symbols=sp.numbered_symbols('tmp'))
        for var,rhs in local:
            statements.append(f'    {var} = {printer.doprint(rhs)}')
        statements.append(f'    {name} = {printer.doprint(value)}')
    statements.append('    return stack(tuple(x + 0*kappa for x in (riccati,O2,O3a,O3b)))')
    # Source consists solely of expressions emitted by the package's fixed
    # symbolic program. No configuration or user input reaches exec.
    namespace = {}
    exec(compile('\n'.join(statements),'<Phase1 staged evaluator>','exec'),namespace)
    return namespace['kernel']


@lru_cache(maxsize=2)
def get_operator(backend='jax'):
    """Return op(kappa,tau,sigma,dphi,*,length,eta,omega,iota2,I2,p2,b2,b3,I4=0,p4=0).

    The default returns an x64 JAX array (4,n). The 'numpy' backend preserves
    object arrays of mpmath scalars. Supply arrays of equal length and scalars
    of the intended precision. dphi must also preserve the input precision.
    Ensure globally positive curvature and length, nonzero eta, and m*omega
    noninteger for m=1,2. These physical-domain conditions belong outside JIT.
    """
    if backend == 'jax':
        import jax
        jax.config.update('jax_enable_x64', True)
        import jax.numpy as xp
    elif backend == 'numpy':
        import numpy as xp
    else:
        raise ValueError('backend must be jax or numpy')
    kernel = _compiled_kernel()

    def operator(kappa,tau,sigma,dphi,*,length,eta,omega,iota2,I2,p2,b2,b3,I4=0,p4=0):
        arrays = [xp.asarray(x, dtype=xp.float64 if backend=='jax' else None) for x in (kappa,tau,sigma)]
        if backend == 'numpy':
            arrays = [x.astype(xp.result_type(x,xp.float64),copy=False) for x in arrays]
        if arrays[0].ndim != 1 or not arrays[0].size or any(x.shape != arrays[0].shape for x in arrays):
            raise ValueError('kappa, tau, sigma must be nonempty profiles of equal length')
        return kernel(*arrays,dphi,length=length,eta=eta,omega=omega,iota2=iota2,
                      I2=I2,p2=p2,b2=b2,b3=b3,I4=I4,p4=p4,stack=xp.stack)
    return operator
