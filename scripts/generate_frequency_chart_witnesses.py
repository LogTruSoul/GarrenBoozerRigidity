"""Generate characteristic-zero frequency witnesses and their exact Bézout data."""

from __future__ import annotations

import math
import sys

import sympy as sp

from generate_pressure_comparison import lean_source
from generate_pressure_obstruction import Jet, bivariate_coefficients, coefficients, invert_polynomial_jet
from verify_cmp_certificates import det3, t3_response, t3_witness_curve


class Laurent:
    """Exact univariate Laurent arithmetic with inversion restricted to monomials."""

    def __init__(self, domain, terms):
        self.domain = domain
        self.terms = {j: a for j, a in terms.items() if a}

    def field(self, a):
        return a if isinstance(a, Laurent) else Laurent(self.domain, {0: self.domain.convert(a)})

    def __bool__(self):
        return bool(self.terms)

    def __neg__(self):
        return Laurent(self.domain, {j: -a for j,a in self.terms.items()})

    def __add__(self, other):
        other = self.field(other)
        result = self.terms.copy()
        for j,a in other.terms.items():
            result[j] = result.get(j,self.domain.zero)+a
        return Laurent(self.domain,result)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-self.field(other))

    def __rsub__(self, other):
        return self.field(other) + (-self)

    def __mul__(self, other):
        other = self.field(other)
        result = {}
        for i,a in self.terms.items():
            for j,b in other.terms.items():
                result[i+j] = result.get(i+j,self.domain.zero)+a*b
        return Laurent(self.domain,result)

    __rmul__ = __mul__

    def __pow__(self, power):
        if power < 0:
            ((j,a),) = self.terms.items()
            return Laurent(self.domain, {j*power: a**power})
        if power == 0:
            return self.field(1)
        if power == 1:
            return self
        half = self**(power//2)
        return half*half if power%2 == 0 else half*half*self

    def __truediv__(self, other):
        return self * self.field(other)**(-1)

    def __rtruediv__(self, other):
        return self.field(other) * self**(-1)


class ExactChart:
    def __init__(self, a, w, p, additional, resonant):
        self.c, self.d = sp.symbols("c d")
        if resonant:
            p_c, solved = t3_witness_curve(a, w, p)
            p_c = sp.Poly(p_c.as_expr(), self.c, domain=sp.QQ)
            self.witness = p_c.clear_denoms(convert=True)[1].primitive()[1]
            solved = sp.Poly(solved.as_expr(), self.c, domain=sp.QQ)
            self.domain = sp.QQ.algebraic_field(sp.CRootOf(self.witness.as_expr(), 0))
            c_alg = self.domain.unit
            t_alg = self.domain.zero
            for v in solved.all_coeffs():
                t_alg = t_alg*c_alg + self.domain.convert(v)
            self.solved = solved
        else:
            self.witness = sp.Poly(0, self.c, domain=sp.ZZ)
            self.solved = sp.Poly(5, self.c, domain=sp.QQ)
            self.domain = sp.QQ
            c_alg, t_alg = map(self.domain.convert, (3,5))
        d = Laurent(self.domain, {1: self.domain.one})
        a,w,p,c,t,i4,p4,s,j,l = [d.field(x) for x in (a,w,p,c_alg,t_alg,*additional)]
        evaluate, columns, k, z = t3_response(a,w,p,c,t,d,i4,p4,s,j,l)
        self.ga = z[0]*k[1]-k[0]*z[1]
        self.gb = z[0]*k[2]-k[0]*z[2]
        k2,t2 = columns(2*d)
        second = evaluate(d,d**2*z[0],-d**2*k[0])
        self.force = det3(k2,t2,[q.c for q in second])
        self.first_raw_a = d*self.ga
        self.first_raw_b = d*self.gb
        self.a = a

    def as_polynomial(self, value, power_shift=0):
        assert all(j+power_shift >= 0 for j in value.terms)
        return sp.Poly.from_dict({(j+power_shift,): c for j,c in value.terms.items()},
                                 self.d, domain=self.domain)

    def reduce_laurent(self, p, inverse, value):
        pole = max(0, -min(value.terms, default=0))
        return (self.as_polynomial(value, pole)*inverse**pole).rem(p)

    def representative(self, dimension):
        if dimension in (4,6):
            p = self.as_polynomial(self.ga)
            q = self.as_polynomial(self.gb)
            assert all(j % 2 == 0 for (j,), _ in p.terms()+q.terms())
            if dimension == 4:
                p -= q.mul_ground((2*(1+self.a**4)).terms[0])
        else:
            p = self.as_polynomial(self.first_raw_a)
            q = None
        raw_p = p
        p = p.monic()
        assert p.degree() == dimension and p.nth(0) != 0
        inverse = sp.Poly(self.d,self.d,domain=self.domain).invert(p)
        if q is None:
            q = self.reduce_laurent(p,inverse,self.gb)
        return p, (q+self.reduce_laurent(p,inverse,self.force)).rem(p), raw_p

    def lift(self, p):
        expr = 0
        for (j,), a in p.rep.terms():
            if self.domain == sp.QQ:
                term = sp.Rational(a)
            else:
                row = a.to_list()
                term = sum(sp.Rational(v)*self.c**i for i,v in enumerate(reversed(row)))
            expr += term*self.d**j
        return sp.Poly(expr,self.d,self.c,domain=sp.QQ)

    def as_integral_biv(self, p):
        return bivariate_coefficients(sp.Poly(p.as_expr(),self.d,self.c,domain=sp.ZZ))

    def chart_data(self, dimension):
        p,q,raw_p = self.representative(dimension)
        pole_b = max(0,-min(self.gb.terms,default=0))
        pole_q = max(0,-min(self.force.terms,default=0))
        max_pole = max(pole_b,pole_q)
        var = sp.Poly(self.d,self.d,domain=self.domain)
        raw_b = self.as_polynomial(self.gb,pole_b)
        raw_q = self.as_polynomial(self.force,pole_q)
        residue_quotient = (var**max_pole*q-var**(max_pole-pole_b)*raw_b-
                            var**(max_pole-pole_q)*raw_q).exquo(p)
        p_lift,q_lift = map(self.lift,(p,q))
        coeff_scale = math.lcm(*(int(v.q) for f in (p_lift,q_lift) for v in f.coeffs()))
        p,q = [f.mul_ground(coeff_scale) for f in (p,q)]
        p_lift,q_lift = map(self.lift,(p,q))
        a,b,gcd = sp.gcdex(p,q)
        assert gcd.is_one
        a_lift,b_lift = map(self.lift,(a,b))
        difference = a_lift*p_lift+b_lift*q_lift-1
        if not self.witness.is_zero:
            difference = difference.exquo(sp.Poly(self.witness.as_expr(),self.d,self.c,domain=sp.QQ))
        else:
            assert difference.is_zero
        common = math.lcm(*(int(v.q) for f in (a_lift,b_lift,difference) for v in f.coeffs()))
        p_c = [int(self.witness.nth(i)) for i in range(self.witness.degree()+1)] if self.witness else [0]
        if self.witness:
            tden, tnum = self.solved.clear_denoms(convert=True)
        else:
            tden, tnum = 1, self.solved
        output = {
            "WitnessQuartic": p_c,
            "WitnessTDenominator": int(tden),
            "WitnessTNumerator": [int(tnum.nth(i)) for i in range(tnum.degree()+1)],
            "CoefficientScale": coeff_scale,
            "Modulus": self.as_integral_biv(p_lift),
            "Representative": self.as_integral_biv(q_lift),
            "BezoutA": self.as_integral_biv(common*a_lift),
            "BezoutB": self.as_integral_biv(common*b_lift),
            "BezoutScale": common,
            "WitnessQuotient": self.as_integral_biv(common*difference) if difference else [[0]],
        }
        raw_p,raw_b,raw_q,residue_quotient = map(self.lift,(raw_p,raw_b,raw_q,residue_quotient))
        raw_scale = math.lcm(*(int(v.q) for f in (raw_p,raw_b,raw_q,residue_quotient) for v in f.coeffs()))
        raw_p,raw_b,raw_q,residue_quotient = [raw_scale*f for f in (raw_p,raw_b,raw_q,residue_quotient)]
        raw_lead = sp.Poly(raw_p.as_expr().coeff(self.d,dimension),self.d,self.c,domain=sp.QQ)
        d_biv = sp.Poly(self.d,self.d,self.c,domain=sp.QQ)
        raw_norm_diff = coeff_scale*raw_p-raw_lead*p_lift
        raw_rest_diff = raw_scale*d_biv**max_pole*q_lift-coeff_scale*(d_biv**(max_pole-pole_b)*raw_b+
            d_biv**(max_pole-pole_q)*raw_q)-residue_quotient*p_lift
        if self.witness:
            divisor = sp.Poly(self.witness.as_expr(),self.d,self.c,domain=sp.QQ)
            raw_norm_diff = raw_norm_diff.exquo(divisor)
            raw_rest_diff = raw_rest_diff.exquo(divisor)
        else:
            assert raw_norm_diff.is_zero and raw_rest_diff.is_zero
        def biv0(f):
            return self.as_integral_biv(f) if f else [[0]]

        output |= {
            "LaurentScale": raw_scale,
            "LaurentModulus": biv0(raw_p),
            "LaurentLeading": biv0(raw_lead)[0],
            "LaurentBase": biv0(raw_b),
            "LaurentForce": biv0(raw_q),
            "LaurentBasePole": pole_b,
            "LaurentForcePole": pole_q,
            "LaurentPhiQuotient": biv0(raw_norm_diff),
            "LaurentResidueQuotient": biv0(residue_quotient),
            "LaurentResidueWitnessQuotient": biv0(raw_rest_diff),
        }
        p_c = sp.Poly(self.witness.as_expr(),self.c,domain=sp.QQ)
        good_chart = sp.Poly(raw_lead.as_expr()*raw_p.as_expr().subs(self.d,0),self.c,domain=sp.QQ)
        if p_c:
            good_a,good_b,gcd = sp.gcdex(p_c,good_chart)
            assert gcd.is_one
        else:
            good_a,good_b = sp.Poly(0,self.c,domain=sp.QQ),sp.Poly(1/good_chart.LC(),self.c,domain=sp.QQ)
        good_scale = math.lcm(*(int(v.q) for f in (good_a,good_b) for v in f.coeffs()))
        output |= {
            "LaurentGoodBezoutA": coefficients(good_a.mul_ground(good_scale)) if good_a else [0],
            "LaurentGoodBezoutB": coefficients(good_b.mul_ground(good_scale)),
            "LaurentGoodBezoutScale": good_scale,
        }
        if dimension in (4,6):
            assert pole_b == 0
            root_factor = sp.Poly(self.d**2+4,self.d,domain=sp.QQ[self.c])
            for label,f in (("Modulus",raw_p),("Base",raw_b)):
                first,rest = sp.Poly(f.as_expr(),self.d,domain=sp.QQ[self.c]).div(root_factor)
                first = sp.Poly(first.as_expr(),self.d,self.c,domain=sp.QQ)
                rest = sp.Poly(rest.as_expr(),self.d,self.c,domain=sp.QQ)
                rest = rest.exquo(sp.Poly(self.witness.as_expr(),self.d,self.c,domain=sp.QQ))
                output |= {f"Resonant{label}FrequencyQuotient": biv0(first),
                           f"Resonant{label}WitnessQuotient": biv0(rest)}
        if dimension == 7:
            raw_a = self.as_polynomial(self.first_raw_a)
            raw_b = self.as_polynomial(self.first_raw_b)
            raw_scale = math.lcm(*(int(v.q) for f in (raw_a,raw_b) for v in f.coeffs()))
            raw_a,raw_b = [f.mul_ground(raw_scale) for f in (raw_a,raw_b)]
            ba,bb,gcd = sp.gcdex(raw_a,raw_b)
            assert gcd.is_one
            raw_bezout_scale = math.lcm(*(int(v.q) for f in (ba,bb) for v in f.coeffs()))
            output |= {
                "RawScale": raw_scale,
                "RawA": coefficients(raw_a),
                "RawB": coefficients(raw_b),
                "RawBezoutA": coefficients(ba.mul_ground(raw_bezout_scale)),
                "RawBezoutB": coefficients(bb.mul_ground(raw_bezout_scale)),
                "RawBezoutScale": raw_bezout_scale,
            }
        return output


def compute(dimensions=(6,4,7)):
    original_inverse = Jet.inverse
    Jet.inverse = lambda jet: invert_polynomial_jet(jet) if hasattr(jet.a,"ring") else original_inverse(jet)
    try:
        R = sp.Rational
        output = {}
        for k,a,w,p,additional in (
            (6,R(4,5),R(2,7),-R(1,9),(0,0,0,0,0)),
            (4,R(1),R(1,3),-R(1,7),(0,0,0,0,0)),
            (7,R(4,5),R(2,7),-R(1,9),(1,2,1,3,2)),
        ):
            if k not in dimensions:
                continue
            chart = ExactChart(a,w,p,additional,k != 7)
            output.update({f"chart{k}{name}": value for name,value in chart.chart_data(k).items()})
        return output
    finally:
        Jet.inverse = original_inverse


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    dimensions = tuple(map(int,sys.argv[1:])) or (6,4,7)
    print(lean_source(compute(dimensions)).replace("generate_pressure_comparison.py", "generate_frequency_chart_witnesses.py")
          .replace("Pressure.ComparisonData", "Generic.WitnessData"), end="")
