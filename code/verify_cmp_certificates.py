"""Single-file exact certificate checker for the local circular QS rigidity theorem.

Run with python -B verify_cmp_certificates.py (SymPy 1.13.1 or 1.14.0). All arithmetic
uses exact rational polynomials or the finite fields stated in the output.
No data files, apparatus-specific libraries, network access or randomness.

The qs_kernel straight-line expressions were generated once by the transverse
Taylor elimination in derive_qs.build_qs with B0=1, N=0; the verifier starts
from these expressions to recompute the pressure resonance and cost resultants.
A separate uneliminated truncated-polynomial construction checks both finite-
field pressure witnesses. Vacuum jets start from the Laplace equation.
"""
import sys
from functools import lru_cache
from time import monotonic

try:
    import resource
except ImportError:
    resource = None

START = monotonic()
import sympy as sp
from sympy.polys.rings import PolyElement, ring

s = sp  # The textbook symbol s=m² is local to the vacuum calculation.
C, N = sp.symbols('c n')


def exact_power(base, exponent):
    if exponent < 0 and isinstance(base, PolyElement):
        return base.ring.one.exquo(base)**(-exponent)
    return base**exponent



# Generated straight-line recurrence for Ric,E2,Ed,Ea.
def qs_kernel(kappa,tau,sigma,dphi,*,length,eta,omega,iota2,I2,p2,b2,b3,I4,p4,stack):
    unit = (kappa[0]*0 + 1)
    length,eta,omega,iota2,I2,I4,p2,p4 = (unit*x for x in (length,eta,omega,iota2,I2,I4,p2,p4))
    b2_0, b2_1, b2_2 = (unit*x for x in b2)
    b3_0, b3_1, b3_2, b3_3 = (unit*x for x in b3)
    def ratio(p,q): return (unit*p)/q
    d1_kappa = dphi(kappa + 0*kappa)
    d1_sigma = dphi(sigma + 0*kappa)
    tmp0 = length*tau
    tmp1 = (eta) ** (-1)
    tmp2 = sigma*tmp1
    tmp3 = kappa*tmp2
    tmp4 = eta/kappa
    tmp5 = kappa*tmp1
    Z_20 = -ratio(1, 2)*(tmp3*(d1_kappa*tmp2 + d1_sigma*tmp5 + omega*tmp5 + tmp0*tmp4) + tmp4*(-d1_kappa*eta/(kappa) ** (2) - tmp0*tmp3))/length
    tmp0 = (eta) ** (-1)
    tmp1 = d1_kappa*tmp0
    tmp2 = kappa*tmp0
    tmp3 = omega*tmp2
    tmp4 = eta/kappa
    tmp5 = length*tau
    Z_11 = -ratio(1, 2)*(sigma*tmp2*(-sigma*tmp3 + tmp1) + tmp2*(d1_sigma*tmp2 + sigma*tmp1 + tmp3 + tmp4*tmp5) + tmp4*(-omega*tmp4 - tmp2*tmp5))/length
    tmp0 = (eta) ** (-1)
    tmp1 = kappa*tmp0
    Z_02 = -ratio(1, 2)*tmp1*(d1_kappa*tmp0 - omega*sigma*tmp1)/length
    d1_Z_20 = dphi(Z_20 + 0*kappa)
    tmp0 = (kappa) ** (-1)
    tmp1 = 2*length
    tmp2 = (eta) ** (-1)
    tmp3 = sigma*tmp2
    tmp4 = length*tau
    tmp5 = kappa*tmp2
    X_20 = (ratio(1, 2))*tmp0*(tmp1*(Z_11*omega + d1_Z_20) - tmp1*(-length*p2 + length*(-b2_0 + (eta) ** (2))) + (-d1_kappa*eta/(kappa) ** (2) - kappa*tmp3*tmp4) ** (2) + (d1_kappa*tmp3 + d1_sigma*tmp5 + eta*tmp0*tmp4 + omega*tmp5) ** (2))/(length) ** (2)
    d1_Z_11 = dphi(Z_11 + 0*kappa)
    tmp0 = (kappa) ** (-1)
    tmp1 = (length) ** (2)
    tmp2 = eta*tmp0
    tmp3 = (eta) ** (-1)
    tmp4 = kappa*tmp3
    tmp5 = length*tau
    tmp6 = tmp4*tmp5
    tmp7 = d1_kappa*tmp3
    tmp8 = omega*tmp4
    X_11 = (ratio(1, 2))*tmp0*(2*b2_1*tmp1 + 2*length*(d1_Z_11 + omega*(2*Z_02 - 2*Z_20)) + 2*(-omega*tmp2 - tmp6)*(-d1_kappa*eta/(kappa) ** (2) - sigma*tmp6) + 2*(-sigma*tmp8 + tmp7)*(d1_sigma*tmp4 + sigma*tmp7 + tmp2*tmp5 + tmp8))/tmp1
    d1_Z_02 = dphi(Z_02 + 0*kappa)
    tmp0 = (kappa) ** (-1)
    tmp1 = 2*length
    tmp2 = (eta) ** (-1)
    tmp3 = kappa*tmp2
    X_02 = (ratio(1, 2))*tmp0*(tmp1*(-Z_11*omega + d1_Z_02) - tmp1*(-b2_2*length - length*p2) + (d1_kappa*tmp2 - omega*sigma*tmp3) ** (2) + (-eta*omega*tmp0 - length*tau*tmp3) ** (2))/(length) ** (2)
    tmp0 = (eta) ** (-1)
    tmp1 = kappa*tmp0
    Ypart_11 = tmp1*(-eta*length - length*(-X_11*sigma*tmp1 + 2*X_20*kappa*tmp0))/length
    tmp0 = (eta) ** (-1)
    tmp1 = kappa*tmp0
    Ypart_02 = -ratio(1, 2)*tmp1*(-2*X_02*sigma*tmp1 + X_11*kappa*tmp0)
    d1_X_11 = dphi(X_11 + 0*kappa)
    d1_Ypart_11 = dphi(Ypart_11 + 0*kappa)
    tmp0 = Z_11*length
    tmp1 = (eta) ** (-1)
    tmp2 = length*tau
    tmp3 = sigma*tmp1
    tmp4 = kappa*tmp3
    tmp5 = eta/kappa
    tmp6 = kappa*tmp1
    tmp7 = 2*X_20
    F2_10 = 6*I2*eta*length + X_11*(-d1_kappa*eta/(kappa) ** (2) - tmp2*tmp4) + Ypart_11*(d1_kappa*tmp3 + d1_sigma*tmp6 + omega*tmp6 + tmp2*tmp5) - 4*eta*(length) ** (2)*p2/omega - eta*tmp0 + 2*kappa*tmp1*(X_20*tmp2 + Ypart_11*omega) - tmp4*(X_11*tmp2 + 2*Ypart_02*omega + d1_Ypart_11) - tmp5*(-Ypart_11*tmp2 + d1_X_11 + kappa*tmp0 + omega*(2*X_02 - tmp7)) - tmp7*(-omega*tmp5 - tmp2*tmp6)
    d1_X_02 = dphi(X_02 + 0*kappa)
    d1_Ypart_02 = dphi(Ypart_02 + 0*kappa)
    tmp0 = (eta) ** (-1)
    tmp1 = d1_kappa*tmp0
    tmp2 = kappa*tmp0
    tmp3 = omega*tmp2
    tmp4 = length*tau
    tmp5 = eta/kappa
    tmp6 = tmp2*tmp4
    F2_01 = 2*X_02*(-d1_kappa*eta/(kappa) ** (2) - sigma*tmp6) - X_11*(-omega*tmp5 - tmp6) + 2*Ypart_02*(d1_sigma*tmp2 + sigma*tmp1 + tmp3 + tmp4*tmp5) - Ypart_11*(-sigma*tmp3 + tmp1) - 2*Z_02*eta*length + kappa*tmp0*(X_11*tmp4 + 2*Ypart_02*omega + d1_Ypart_11) - 2*sigma*tmp2*(X_02*tmp4 - Ypart_11*omega + d1_Ypart_02) - 2*tmp5*(-X_11*omega - Ypart_02*tmp4 + Z_02*kappa*length + d1_X_02)
    h_20 = (ratio(1, 2))*F2_01*eta/(kappa*omega)
    d1_X_20 = dphi(X_20 + 0*kappa)
    d1_h_20 = dphi(h_20 + 0*kappa)
    tmp0 = Z_20*length
    tmp1 = length*tau
    tmp2 = (eta) ** (-1)
    tmp3 = sigma*tmp2
    tmp4 = kappa*tmp3
    tmp5 = eta/kappa
    tmp6 = kappa*tmp2
    Z_30 = -ratio(1, 3)*(2*X_20*(-d1_kappa*eta/(kappa) ** (2) - tmp1*tmp4) - 2*eta*tmp0 + 2*h_20*(d1_kappa*tmp3 + d1_sigma*tmp6 + omega*tmp6 + tmp1*tmp5) + tmp4*(X_20*tmp1 + Ypart_11*omega + d1_h_20) + tmp5*(X_11*omega + d1_X_20 - h_20*tmp1 + kappa*tmp0))/length
    tmp0 = Z_11*length
    tmp1 = length*tau
    tmp2 = (eta) ** (-1)
    tmp3 = kappa*tmp2
    tmp4 = d1_kappa*tmp2
    tmp5 = omega*tmp3
    tmp6 = 2*h_20
    tmp7 = eta/kappa
    tmp8 = tmp1*tmp3
    tmp9 = 2*X_20
    Z_21 = -ratio(1, 3)*(2*X_11*(-d1_kappa*eta/(kappa) ** (2) - sigma*tmp8) + 2*Ypart_11*(d1_sigma*tmp3 + sigma*tmp4 + tmp1*tmp7 + tmp5) + 4*eta*(length) ** (2)*p2/omega - 2*eta*tmp0 + sigma*tmp3*(X_11*tmp1 + d1_Ypart_11 + omega*(2*Ypart_02 - tmp6)) + tmp3*(X_20*tmp1 + Ypart_11*omega + d1_h_20) + tmp6*(-sigma*tmp5 + tmp4) + tmp7*(-Ypart_11*tmp1 + d1_X_11 + kappa*tmp0 + omega*(2*X_02 - tmp9)) + tmp9*(-omega*tmp7 - tmp8))/length
    tmp0 = length*tau
    tmp1 = (eta) ** (-1)
    tmp2 = kappa*tmp1
    tmp3 = d1_kappa*tmp1
    tmp4 = omega*tmp2
    tmp5 = eta/kappa
    tmp6 = tmp0*tmp2
    tmp7 = 2*Ypart_02
    Z_12 = -ratio(1, 3)*(2*X_02*(-d1_kappa*eta/(kappa) ** (2) - sigma*tmp6) + 2*X_11*(-omega*tmp5 - tmp6) + 2*Ypart_11*(-sigma*tmp4 + tmp3) - 2*Z_02*eta*length + sigma*tmp2*(X_02*tmp0 - Ypart_11*omega + d1_Ypart_02) + tmp2*(X_11*tmp0 + d1_Ypart_11 + omega*(-2*h_20 + tmp7)) + tmp5*(-X_11*omega - Ypart_02*tmp0 + Z_02*kappa*length + d1_X_02) + tmp7*(d1_sigma*tmp2 + sigma*tmp3 + tmp0*tmp5 + tmp4))/length
    tmp0 = length*tau
    tmp1 = (eta) ** (-1)
    tmp2 = kappa*tmp1
    Z_03 = -ratio(1, 3)*(2*X_02*(-eta*omega/kappa - tmp0*tmp2) + 2*Ypart_02*(d1_kappa*tmp1 - omega*sigma*tmp2) + 4*eta*(length) ** (2)*p2/omega + tmp2*(X_02*tmp0 - Ypart_11*omega + d1_Ypart_02))/length
    d1_Z_30 = dphi(Z_30 + 0*kappa)
    tmp0 = (kappa) ** (-1)
    tmp1 = 2*length
    tmp2 = kappa*length
    tmp3 = 2*eta*length
    tmp4 = length*p2
    tmp5 = length*tau
    tmp6 = (eta) ** (-1)
    tmp7 = sigma*tmp6
    tmp8 = kappa*tmp6
    X_30 = (ratio(1, 2))*tmp0*(tmp1*(Z_21*omega + d1_Z_30) - tmp1*(eta*tmp4 + length*(2*b2_0*eta - b3_0 - (eta) ** (3))) + tmp3*(length*(-b2_0 + (eta) ** (2)) - tmp4) - tmp3*(-X_20*tmp2 + Z_11*omega + d1_Z_20) + 2*(-d1_kappa*eta/(kappa) ** (2) - tau*tmp2*tmp7)*(X_11*omega + Z_20*tmp2 + d1_X_20 - h_20*tmp5) + 2*(X_20*tmp5 + Ypart_11*omega + d1_h_20)*(d1_kappa*tmp7 + d1_sigma*tmp8 + eta*tmp0*tmp5 + omega*tmp8))/(length) ** (2)
    d1_Z_21 = dphi(Z_21 + 0*kappa)
    tmp0 = (kappa) ** (-1)
    tmp1 = (length) ** (2)
    tmp2 = 2*eta
    tmp3 = b2_1*tmp2
    tmp4 = kappa*length
    tmp5 = length*tau
    tmp6 = (eta) ** (-1)
    tmp7 = d1_kappa*tmp6
    tmp8 = kappa*tmp6
    tmp9 = omega*tmp8
    tmp10 = eta*tmp0
    tmp11 = tmp5*tmp8
    X_21 = (ratio(1, 2))*tmp0*(-length*tmp2*(-X_11*tmp4 + d1_Z_11 + omega*(2*Z_02 - 2*Z_20)) + 2*length*(d1_Z_21 + omega*(2*Z_12 - 3*Z_30)) - tmp1*tmp3 - 2*tmp1*(-b3_1 + tmp3) + 2*(-omega*tmp10 - tmp11)*(X_11*omega + Z_20*tmp4 + d1_X_20 - h_20*tmp5) + 2*(-sigma*tmp9 + tmp7)*(X_20*tmp5 + Ypart_11*omega + d1_h_20) + 2*(-d1_kappa*eta/(kappa) ** (2) - sigma*tmp11)*(-Ypart_11*tmp5 + Z_11*tmp4 + d1_X_11 + omega*(2*X_02 - 2*X_20)) + 2*(X_11*tmp5 + d1_Ypart_11 + omega*(2*Ypart_02 - 2*h_20))*(d1_sigma*tmp8 + sigma*tmp7 + tmp10*tmp5 + tmp9))/tmp1
    d1_Z_12 = dphi(Z_12 + 0*kappa)
    tmp0 = (kappa) ** (-1)
    tmp1 = length*p2
    tmp2 = 2*eta
    tmp3 = length*tmp2
    tmp4 = 2*length
    tmp5 = kappa*length
    tmp6 = (eta) ** (-1)
    tmp7 = d1_kappa*tmp6
    tmp8 = kappa*tmp6
    tmp9 = omega*tmp8
    tmp10 = length*tau
    tmp11 = tmp10*tmp8
    tmp12 = eta*tmp0
    X_12 = (ratio(1, 2))*tmp0*(tmp3*(-b2_2*length - tmp1) - tmp3*(-X_02*tmp5 - Z_11*omega + d1_Z_02) + tmp4*(d1_Z_12 + omega*(3*Z_03 - 2*Z_21)) - tmp4*(eta*tmp1 + length*(b2_2*tmp2 - b3_2)) + 2*(-omega*tmp12 - tmp11)*(-Ypart_11*tmp10 + Z_11*tmp5 + d1_X_11 + omega*(2*X_02 - 2*X_20)) + 2*(-sigma*tmp9 + tmp7)*(X_11*tmp10 + d1_Ypart_11 + omega*(2*Ypart_02 - 2*h_20)) + 2*(-d1_kappa*eta/(kappa) ** (2) - sigma*tmp11)*(-X_11*omega - Ypart_02*tmp10 + Z_02*kappa*length + d1_X_02) + 2*(X_02*tmp10 - Ypart_11*omega + d1_Ypart_02)*(d1_sigma*tmp8 + sigma*tmp7 + tmp10*tmp12 + tmp9))/(length) ** (2)
    d1_Z_03 = dphi(Z_03 + 0*kappa)
    tmp0 = (kappa) ** (-1)
    tmp1 = (length) ** (2)
    tmp2 = length*tau
    tmp3 = (eta) ** (-1)
    tmp4 = kappa*tmp3
    X_03 = (ratio(1, 2))*tmp0*(2*b3_3*tmp1 + 2*length*(-Z_12*omega + d1_Z_03) + 2*(d1_kappa*tmp3 - omega*sigma*tmp4)*(X_02*tmp2 - Ypart_11*omega + d1_Ypart_02) + 2*(-eta*omega*tmp0 - tmp2*tmp4)*(-X_11*omega - Ypart_02*tmp2 + Z_02*kappa*length + d1_X_02))/tmp1
    tmp0 = kappa*length
    tmp1 = (eta) ** (2)
    tmp2 = eta/kappa
    tmp3 = (eta) ** (-1)
    tmp4 = kappa*tmp3
    tmp5 = sigma*tmp3
    tmp6 = kappa*tmp5
    Ypart_21 = tmp4*(X_20*tmp0 + Z_11*tmp2*(d1_kappa*tmp5 + d1_sigma*tmp4 + length*tau*tmp2) - d1_Z_20 + eta*length*(-X_11*tmp6 + 2*X_20*tmp4 + Ypart_11*tmp2) - length*p2 + length*tmp1 + 2*length*(-b2_0 + tmp1) - length*(-2*X_11*h_20 + 2*X_20*Ypart_11 - X_21*tmp6 + 3*X_30*kappa*tmp3) - (Z_11*tmp6 - 2*Z_20*tmp4)*(-d1_kappa*eta/(kappa) ** (2) - tau*tmp0*tmp5))/length
    tmp0 = (kappa) ** (-1)
    tmp1 = (eta) ** (-1)
    tmp2 = kappa*tmp1
    tmp3 = 2*tmp2
    tmp4 = Z_11*tmp2
    tmp5 = length*tau*tmp2
    tmp6 = 2*eta*tmp0
    tmp7 = sigma*tmp3
    tmp8 = eta*length
    Ypart_12 = (ratio(1, 2))*tmp2*(X_11*kappa*length + Z_02*tmp6*(d1_kappa*sigma*tmp1 + d1_sigma*tmp2 + tau*tmp0*tmp8) + Z_11*d1_kappa*tmp0 - 2*b2_1*length - d1_Z_11 - length*(-4*X_02*h_20 - X_12*tmp7 + 4*X_20*Ypart_02 + 2*X_21*kappa*tmp1) + tmp5*(-Z_20*tmp3 + sigma*tmp4) + tmp8*(-X_02*tmp7 + X_11*tmp2 + Ypart_02*tmp6) - (Z_02*tmp7 - tmp4)*(-d1_kappa*eta/(kappa) ** (2) - sigma*tmp5))/length
    tmp0 = (eta) ** (-1)
    tmp1 = kappa*tmp0
    tmp2 = sigma*tmp1
    Ypart_03 = (ratio(1, 3))*tmp1*(X_02*kappa*length + 2*Z_02*d1_kappa/kappa - 2*b2_2*length - d1_Z_02 + kappa*length*tau*tmp0*(2*Z_02*tmp2 - Z_11*tmp1) - length*p2 - length*(-2*X_02*Ypart_11 - 3*X_03*tmp2 + 2*X_11*Ypart_02 + X_12*kappa*tmp0))/length
    d1_X_21 = dphi(X_21 + 0*kappa)
    d1_Ypart_21 = dphi(Ypart_21 + 0*kappa)
    tmp0 = length*tau
    tmp1 = (eta) ** (2)
    tmp2 = (length) ** (2)
    tmp3 = (omega) ** (-1)
    tmp4 = kappa*length
    tmp5 = 2*h_20
    tmp6 = eta/kappa
    tmp7 = (eta) ** (-1)
    tmp8 = kappa*tmp7
    tmp9 = 3*X_30
    tmp10 = 2*Z_20
    tmp11 = sigma*tmp7
    tmp12 = 2*X_20
    tmp13 = kappa*tmp11
    F3_20 = -4*I2*(-length*p2 + length*tmp1 + 2*length*(-b2_0 + tmp1)) - 4*I4*length + 2*X_11*(X_11*omega + Z_20*tmp4 + d1_X_20 - h_20*tmp0) + X_21*(-d1_kappa*eta/(kappa) ** (2) - tau*tmp11*tmp4) + 2*Ypart_11*(X_20*tmp0 + Ypart_11*omega + d1_h_20) + Ypart_21*(d1_kappa*tmp11 + d1_sigma*tmp8 + omega*tmp8 + tmp0*tmp6) + 2*Z_11*(-X_20*tmp4 + Z_11*omega + d1_Z_20) - Z_21*eta*length + 3*kappa*tmp7*(X_30*tmp0 + Ypart_21*omega + iota2*tmp8) + 8*p2*tmp1*tmp2*tmp3 - p2*tmp2*tmp3*(2*b2_0 - 2*b2_2 - 3*tmp1) - tmp10*(-X_11*tmp4 + d1_Z_11 + omega*(2*Z_02 - tmp10)) - tmp12*(-Ypart_11*tmp0 + Z_11*tmp4 + d1_X_11 + omega*(2*X_02 - tmp12)) - tmp13*(X_21*tmp0 + 2*Ypart_12*omega + d1_Ypart_21 - iota2*tmp13) - tmp5*(X_11*tmp0 + d1_Ypart_11 + omega*(2*Ypart_02 - tmp5)) - tmp6*(-Ypart_21*tmp0 + Z_21*tmp4 + d1_X_21 - iota2*tmp6 + omega*(2*X_12 - tmp9)) - tmp9*(-omega*tmp6 - tmp0*tmp8)
    d1_X_12 = dphi(X_12 + 0*kappa)
    d1_Ypart_12 = dphi(Ypart_12 + 0*kappa)
    tmp0 = Ypart_11*omega
    tmp1 = length*tau
    tmp2 = Z_11*omega
    tmp3 = kappa*length
    tmp4 = X_11*omega
    tmp5 = (eta) ** (-1)
    tmp6 = d1_kappa*tmp5
    tmp7 = kappa*tmp5
    tmp8 = omega*tmp7
    tmp9 = 2*Ypart_21
    tmp10 = eta/kappa
    tmp11 = tau*tmp3*tmp5
    tmp12 = 2*X_21
    tmp13 = iota2*tmp7
    F3_11 = 8*I2*b2_1*length + 4*X_02*(Z_20*tmp3 + d1_X_20 - h_20*tmp1 + tmp4) + 2*X_12*(-d1_kappa*eta/(kappa) ** (2) - sigma*tmp11) - 4*X_20*(-Ypart_02*tmp1 + Z_02*kappa*length + d1_X_02 - tmp4) + 4*Ypart_02*(X_20*tmp1 + d1_h_20 + tmp0) + 2*Ypart_12*(d1_sigma*tmp7 + sigma*tmp6 + tmp1*tmp10 + tmp8) + 4*Z_02*(-X_20*tmp3 + d1_Z_20 + tmp2) - 2*Z_12*eta*length - 4*Z_20*(-X_02*tmp3 + d1_Z_02 - tmp2) - 4*b2_1*(length) ** (2)*p2/omega - 4*h_20*(X_02*tmp1 + d1_Ypart_02 - tmp0) + 2*kappa*tmp5*(X_21*tmp1 + 2*Ypart_12*omega + d1_Ypart_21 - sigma*tmp13) - 2*sigma*tmp7*(X_12*tmp1 + d1_Ypart_12 + omega*(3*Ypart_03 - tmp9) + tmp13) - 2*tmp10*(-Ypart_12*tmp1 + Z_12*tmp3 + d1_X_12 + omega*(3*X_03 - tmp12)) - tmp12*(-omega*tmp10 - tmp11) - tmp9*(-sigma*tmp8 + tmp6)
    d1_X_03 = dphi(X_03 + 0*kappa)
    d1_Ypart_03 = dphi(Ypart_03 + 0*kappa)
    tmp0 = 2*b2_2
    tmp1 = (eta) ** (2)
    tmp2 = (omega) ** (-1)
    tmp3 = (length) ** (2)
    tmp4 = length*tau
    tmp5 = kappa*length
    tmp6 = (eta) ** (-1)
    tmp7 = d1_kappa*tmp6
    tmp8 = kappa*tmp6
    tmp9 = omega*tmp8
    tmp10 = eta/kappa
    tmp11 = tau*tmp5*tmp6
    tmp12 = iota2*tmp8
    F3_02 = -4*I2*(-length*p2 - length*tmp0) - 4*I4*length + 2*X_02*(-Ypart_11*tmp4 + Z_11*tmp5 + d1_X_11 + omega*(2*X_02 - 2*X_20)) + 3*X_03*(-d1_kappa*eta/(kappa) ** (2) - sigma*tmp11) - 2*X_11*(-X_11*omega - Ypart_02*tmp4 + Z_02*kappa*length + d1_X_02) - X_12*(-omega*tmp10 - tmp11) + 2*Ypart_02*(X_11*tmp4 + d1_Ypart_11 + omega*(2*Ypart_02 - 2*h_20)) + 3*Ypart_03*(d1_sigma*tmp8 + sigma*tmp7 + tmp10*tmp4 + tmp9) - 2*Ypart_11*(X_02*tmp4 - Ypart_11*omega + d1_Ypart_02) - Ypart_12*(-sigma*tmp9 + tmp7) + 2*Z_02*(-X_11*tmp5 + d1_Z_11 + omega*(2*Z_02 - 2*Z_20)) - 3*Z_03*eta*length - 2*Z_11*(-X_02*tmp5 - Z_11*omega + d1_Z_02) + kappa*tmp6*(X_12*tmp4 + d1_Ypart_12 + omega*(3*Ypart_03 - 2*Ypart_21) + tmp12) - 8*p2*tmp1*tmp2*tmp3 + p2*tmp2*tmp3*(2*b2_0 - tmp0 - 3*tmp1) - 3*sigma*tmp8*(X_03*tmp4 - Ypart_12*omega + d1_Ypart_03 - sigma*tmp12) - 3*tmp10*(-X_12*omega - Ypart_03*tmp4 + Z_03*kappa*length + d1_X_03 - iota2*tmp10)
    h_30 = (ratio(1, 6))*F3_11*eta/(kappa*omega)
    riccati = d1_sigma - 2*(eta) ** (2)*length*(I2 - tau)/(kappa) ** (2) + omega*((eta) ** (4)/(kappa) ** (4) + (sigma) ** (2) + 1)
    d1_F2_01 = dphi(F2_01 + 0*kappa)
    tmp0 = (eta) ** (-1)
    tmp1 = (kappa) ** (-1)
    tmp2 = (omega) ** (-1)
    O2 = F2_01*eta*tmp1*tmp2*(-d1_kappa*tmp0 + 2*kappa*omega*sigma*tmp0) + F2_10 + 2*kappa*tmp0*(-ratio(1, 2)*F2_01*d1_kappa*eta*tmp2/(kappa) ** (2) + (ratio(1, 2))*d1_F2_01*eta*tmp1*tmp2)
    d1_F3_11 = dphi(F3_11 + 0*kappa)
    tmp0 = (kappa) ** (-1)
    tmp1 = (omega) ** (-1)
    tmp2 = (eta) ** (-1)
    O3a = (ratio(1, 2))*F3_11*eta*tmp0*tmp1*(-d1_kappa*tmp2 + 2*kappa*omega*sigma*tmp2) + F3_20 + 3*kappa*tmp2*(-ratio(1, 6)*F3_11*d1_kappa*eta*tmp1/(kappa) ** (2) + (ratio(1, 6))*d1_F3_11*eta*tmp0*tmp1)
    O3b = F3_02
    return stack(tuple(x + 0*kappa for x in (riccati,O2,O3a,O3b)))


class Jet:
    """Scalar in K[q]/q^3, with K a SymPy exact coefficient field."""

    def __init__(self, a, b, c):
        self.a, self.b, self.c = a, b, c

    def __getitem__(self, index):
        # The staged kernel indexes a profile once to construct its scalar unit.
        if index != 0:
            raise IndexError(index)
        return self

    def __add__(self, other):
        if not isinstance(other, Jet):
            # SymPy FracElement.zero + a Python int can return that int
            # verbatim. Keep the coefficient field through later inversions.
            if isinstance(other, int) and hasattr(self.a, 'field'):
                other = self.a.field(other)
            return Jet(self.a+other, self.b, self.c)
        return Jet(self.a+other.a, self.b+other.b, self.c+other.c)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.a, -self.b, -self.c)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Jet):
            return Jet(self.a*other, self.b*other, self.c*other)
        return Jet(self.a*other.a,
                   self.a*other.b + self.b*other.a,
                   self.a*other.c + self.b*other.b + self.c*other.a)

    __rmul__ = __mul__

    def inverse(self):
        if not self.a:
            raise ZeroDivisionError('zero constant denominator in the staged equations')
        inv = exact_power(self.a, -1)
        return Jet(inv, -self.b*inv**2, (self.b**2*inv-self.c)*inv**2)

    def __truediv__(self, other):
        if isinstance(other, Jet):
            return self*other.inverse()
        return Jet(self.a/other, self.b/other, self.c/other)

    def __rtruediv__(self, other):
        return self.inverse()*other

    def __pow__(self, exponent):
        if exponent < 0:
            return self.inverse()**(-exponent)
        if exponent == 0:
            return self*0 + 1
        if exponent == 1:
            return self
        half = self**(exponent//2)
        square = half*half
        return square*self if exponent%2 else square


def det3(a, b, f):
    return (a[0]*(b[1]*f[2]-b[2]*f[1]) - b[0]*(a[1]*f[2]-a[2]*f[1])
            + f[0]*(a[1]*b[2]-a[2]*b[1]))



def _quartic(c,n):
    return (448084224*c**4+(74680704*n+1059754752)*c**3
            +(-18670176*n**2+143138016*n+866293344)*c**2
            +(1555848*n**2+72306360*n+278609520)*c
            +1166886*n**3+4244184*n**2+6728862*n+26094521)


def _t_numbers(c,n):
    numerator = -(5334336*c**3+(592704*n+9716112)*c**2
                  +(444528*n**2-2870028*n+2681196)*c
                  +436590*n**2-2449167*n-997489)
    return numerator,42336*(7*n+4)


def negative_polynomial(m):
    """Linear resonance quartic for toroidal mode m, with positive leading coefficient."""
    return sp.Poly(_quartic(C,m*m),C,domain=sp.QQ)


def _rows(one,d,c,t,k1,t1,s1,divide):
    zero = one*0
    w = one/3
    mean = 661*one/252
    shear = -(5292*c**2+8127*c+5513)/2646
    b30 = (7056*c**2+61992*c-1764*t+54373)/5292
    kernel = qs_kernel

    def evaluate(k2,t2):
        s2 = divide(4*k1*t1-w*(s1**2+4*k1**2)-2*t2,2*d)
        def derivative(jet):
            return Jet(zero,d*jet.b,2*d*jet.c)
        rows = kernel(Jet(one,k1,k2),Jet(zero,t1,t2),Jet(zero,s1,s2),derivative,
                      length=one,eta=one,omega=w,iota2=shear,I2=w,p2=-one/7,
                      b2=(mean+c,zero,mean-c),b3=(b30,zero,t,zero),
                      I4=zero,p4=zero,stack=tuple)
        assert all(not r.a for r in rows)
        assert not rows[0].b and not rows[0].c and not rows[1].b
        return tuple(r.b for r in rows[2:]),tuple(r.c for r in rows[1:])

    linear,force = evaluate(zero,zero)
    _,with_k = evaluate(one,zero)
    _,with_t = evaluate(zero,d)
    K = tuple(a-b for a,b in zip(with_k,force))
    T = tuple(divide(a-b,d) for a,b in zip(with_t,force))
    assert K[0] == -2*(84*c-63*(2*d)**2+79)/21 and T[0] == 2*(84*c+43)/7
    return linear,K,T,force


@lru_cache(maxsize=1)
def generic_rows():
    """Return linear cubic rows and quadratic K,T,F columns over QQ[d,c,t].

    Fourier derivative d=i*m. Polarization is (K1,T1)=d²(B,-A).
    Divide F by (d² B/(m²-1))² to normalize the radial displacement to 1.
    """
    R,d,c,t = ring('d,c,t',sp.QQ)
    A,B = -2*(84*c-63*d**2+79)/21,2*(84*c+43)/7
    return _rows(R.one,d,c,t,d**2*B,-d**2*A,2*d*A,lambda a,b:a.exquo(b))


def real_roots():
    P = _quartic(C,N)
    sign,factors = sp.factor_list(sp.discriminant(P,C),N)
    assert sign > 0 and len(factors)==2
    disc = None
    for factor,exp in factors:
        if exp == 1:
            disc = sp.Poly(factor,N,domain=sp.QQ)
        else:
            assert exp==2 and factor==7*N+4
    assert disc is not None and disc.degree()==9
    lo,hi=sp.Rational(239,5),sp.Rational(287,6)
    assert disc.count_roots(4,sp.oo)==disc.count_roots(lo,hi)==1
    assert 36<lo<hi<49
    assert negative_polynomial(2).count_roots(-sp.oo,sp.oo)==2
    assert negative_polynomial(7).count_roots(-sp.oo,sp.oo)==4
    print('disc_c(P)=',sign,'*(7n+4)^2*',disc.as_expr())
    print('Sturm counts: the discriminant has just one zero on [4,infinity), in (239/5,287/6), between 36 and 49.')
    print('Real c roots at n=4 and 49: 2 and 4. The quartic has constant nonzero leading coefficient.')
    print('Hence |m|=2,...,6 each has 2 distinct real resonances; every |m|>=7 has 4.')



def global_bound():
    """Exact all-mode lower bound, proved by eliminating the level C_unit=116."""
    from sympy.polys.rings import ring
    _,kcol,tcol,force=generic_rows()
    det=det3(kcol,tcol,force)
    ell=[kcol[(i+1)%3]*tcol[(i+2)%3]-kcol[(i+2)%3]*tcol[(i+1)%3] for i in range(3)]
    ring_cn,c,n=ring('c,n',s.QQ)
    P=_quartic(c,n)
    tnum,tden=_t_numbers(c,n)
    assert tden==42336*(7*n+4)
    def specialize(poly,power):
        # All three used components are real even polynomials in d=i*m.
        result=ring_cn.zero
        for (jd,jc,jt),coeff in poly.items():
            assert jd%2==0 and jt<=power
            result+=coeff*(-n)**(jd//2)*c**jc*tnum**jt*tden**(power-jt)
        return result.rem(P)
    # D=tden² det(K,T,F_poly); E1,E2 are tden times the two cofactors.
    D=specialize(det,2)
    E1,E2=(specialize(e,1) for e in ell[1:])
    dual=128*((324*n*n-27*n+1)*E1**2+2*(27*n-1)*E1*E2+(9*n+1)*E2**2)/9
    A=-2*(84*c+63*n+79)/21
    B=2*(84*c+43)/7
    # F_poly is quadratic in the section (K1,T1)=d²(B,-A); its squared
    # axis-displacement norm is n*(n*B²+A²)/(n-1)². This power differs
    # from the F=1 normalization. Positive denominators preserve the sign.
    num=(D**2*(n-1)**4).rem(P)
    den=(tden**2*n**2*(n*B**2+A**2)**2*dual).rem(P)
    remainder=(num-116**2*den).rem(P)
    content,remainder=remainder.primitive()
    assert content>0
    result=P.resultant(remainder)
    poly=s.Poly(result.as_expr(),N,domain=s.QQ).clear_denoms(convert=True)[1].primitive()[1]
    assert poly.degree()==102
    factors=poly.sqf_list()[1]
    assert sorted((f.degree(),j) for f,j in factors)==[(1,16),(1,24),(62,1)]
    for f,_ in factors:
        assert all(z>0 for z in f.monic().shift(9).all_coeffs())
    # R cannot vanish at a real resonance for n>=9. The only change in the
    # number of real roots of P occurs between n=36 and 49. Check each of
    # the two connected parameter intervals at one full set of real roots.
    delta=s.Poly(s.discriminant(P.as_expr(),C),N,domain=s.QQ)
    assert delta.count_roots(9,s.oo)==delta.count_roots(36,49)==1
    anch={}
    for m,expected in ((3,2),(7,4)):
        nval=m*m
        r=s.Poly(remainder.as_expr().subs(N,nval),C,domain=s.QQ)
        anchor=negative_polynomial(m)
        pts=anchor.intervals(eps=s.Rational(1,10**12))
        assert len(pts)==expected
        for (left,right),mult in pts:
            assert mult==1 and r.count_roots(left,right)==0 and r.eval((left+right)/2)>0
        anch[nval]=expected
    print('Global bound for single-mode tangents: U=Dbar²*(n-1)^4 - 116²*Tden²*n²*(n B²+A²)²*Edual.')
    print('Dbar=Tden² det(K,T,F_poly); Edual=Tden² ell[1:3]^T S ell[1:3]; F_poly uses (K1,T1)=d²(B,-A).')
    print('C_unit²=num/den, num=Dbar²(n-1)^4; den=Tden² n²(nB²+A²)² Edual. U has the sign of C_unit²-116².')
    print('res_c(P,U mod P): degree 102; squarefree factors and multiplicities:',[(f.degree(),j) for f,j in factors])
    print('Each monic factor is strictly coefficient-positive after shifting n=9+y. No level crossing for n>=9.')
    print('Exactly one quartic discriminant zero on n>=9, in (36,49); signed Sturm anchor counts:',anch)
    print('Every real resonance for integer m>=3 has C_F >= C_unit > 116.')
    return N,num.as_expr(),den.as_expr()


def pressure_resultants():
    """Eliminate the free third-order strength, then both free doubled-axis inputs."""
    linear, kcol, tcol, force = generic_rows()
    cn,c,n,t = ring('c,n,t',sp.QQ)
    def to_real(poly):
        result=cn.zero
        for (jd,jc,jt),v in poly.items():
            assert jd%2==0
            result+=v*(-n)**(jd//2)*c**jc*t**jt
        return result
    le = [to_real(row).exquo(-n) for row in linear]
    tnum,tden=_t_numbers(c,n)
    P=_quartic(c,n)
    assert le[0].degree(t)==le[1].degree(t)==1
    pivot=le[0].diff(t)
    residue=le[0].compose(t,cn.zero)
    assert pivot and pivot.degree(c)==0 and pivot.degree(n)==1
    assert tden*residue+pivot*tnum==0
    remaining=tden*le[1].compose(t,cn.zero)+le[1].diff(t)*tnum
    ratio=remaining.exquo(P)
    assert ratio.is_ground and ratio
    assert P.compose(c,cn.ground_new(-sp.QQ(43,84)))==1134*(7*n+4)**2*(21*n-50)
    print("T1 linear elimination: d=i*m, n=m²; T denominator =",tden,
          "; first t-pivot =",pivot,"; second cleared row/P =",ratio)
    assert P.degree(n)==3 and P.coeff_wrt(n,3)==1166886
    print("At fixed c the resonance polynomial has degree 3 in n; the maximal active M alone contributes M+M at 2M.")
    real_roots()

    R,c,n=ring('c,n',sp.QQ)
    P=_quartic(c,n)
    tnum,tden=_t_numbers(c,n)
    reduced = R.zero
    for (jd,jc,jt),v in det3(kcol,tcol,force).items():
        assert jd%2==0 and jt<=2
        reduced+=v*(-n)**(jd//2)*c**jc*tnum**jt*tden**(2-jt)
    reduced=reduced.rem(P).primitive()[1]
    resultant=sp.Poly(P.resultant(reduced).as_expr(),N,domain=sp.QQ)
    known=sp.Poly(N**8*(7*N+4)**12,N,domain=sp.QQ)
    H=resultant.exquo(known).clear_denoms(convert=True)[1].primitive()[1]
    # Fix the sign of the primitive resultant to the published residue convention.
    if H.LC()>0:
        H=-H
    residues=[int(H.eval(i)%17) for i in range(17)]
    assert resultant.degree()==43 and H.degree()==23
    assert residues==[2,12,7,9,14,2,11,8,11,6,4,1,14,6,11,12,3]
    assert all(residues)
    print("T1 det[K,T,F]: remainder degrees c,n =",reduced.degree(c),reduced.degree(n))
    print("Res_c degree 43 = const*n^8*(7n+4)^12*H23. H23 at 0..16 mod 17 =",residues)


def field_response_check():
    """Cubic field response from the transverse disk one-form on the circular axis."""
    u,v,d=sp.symbols('u v d')
    b=sp.symbols('b0:4')
    P=sum(b[j]*u**(3-j)*v**j for j in range(4))
    # X3=P by the metric, and the Jacobian sets Y3_v=−P_u.
    Y=-sp.integrate(P.diff(u),v)
    w=sp.Rational(1,3)
    def chi(f):
        return u*f.diff(v)-v*f.diff(u)
    A=d*P+w*chi(P)-w*v*P.diff(u)+w*u*Y.diff(u)
    C=d*Y+w*chi(Y)-w*v*P.diff(v)+w*u*Y.diff(v)
    forcing=sp.Poly(C.diff(u)-A.diff(v),u,v)
    h=forcing.coeff_monomial(u*v)/(6*w)
    H=sp.Matrix([forcing.coeff_monomial(u**2)+3*d*h,forcing.coeff_monomial(v**2)]).jacobian(b)
    m=sp.symbols('m', real=True)
    H=H.subs(d,2*sp.I*m)
    def moment(i,j):
        k=i+j
        return 0 if k%2 else sp.factorial2(5-k)*sp.factorial2(k-1)/48
    W=sp.Matrix(4,4,moment)
    n=m*m
    S=sp.Rational(128,9)*sp.Matrix([[324*n*n-27*n+1,27*n-1],[27*n-1,9*n+1]])
    assert (H*W.inv()*H.H-S).applyfunc(sp.expand)==sp.zeros(2)
    assert sp.factor(S.det()-4096*m**2*(6*m-2)**2*(6*m+2)**2/9)==0
    print("T1 m+m=2m physical response: reconstructed 2x4 field derivative and positive dual Gram; 16W =",(16*W).tolist())


def m2_intervals(ratio_unit):
    """Certify the two m=2 minima, including the physical F=1 vs unit-axis change."""
    n,num,den=ratio_unit
    P=negative_polynomial(2)
    c=P.gens[0]
    def poly(expr):
        return sp.Poly(expr,c,domain=sp.QQ)
    D=poly(den.subs(n,4))
    unit=(poly(num.subs(n,4))*D.invert(P)).rem(P)
    A=-2*(84*c+63*4+79)/21
    B=2*(84*c+43)/7
    size=(poly(4*B**2+A**2)*poly(4*B**2).invert(P)).rem(P)
    radial=(unit*size**2).rem(P)
    intervals=P.intervals(eps=sp.Rational(1,10**18))
    assert len(intervals)==2
    limits=[(115547260,110971082),(432744614,24669679)]
    for ((ab,multiplicity),costs) in zip(intervals,limits):
        assert multiplicity==1
        for value,lower in zip((radial,unit),costs):
            small=sp.Rational(lower,10**6)
            large=small+sp.Rational(1,10**6)
            for shifted,sign in ((value-small**2,1),(large**2-value,1)):
                assert shifted.count_roots(*ab)==0 and sp.sign(shifted.eval(sum(ab)/2))==sign
        print(f"T1 m=2: root in {ab}; C_F in ({costs[0]/1e6:.6f},{(costs[0]+1)/1e6:.6f}), "
              f"C_unit in ({costs[1]/1e6:.6f},{(costs[1]+1)/1e6:.6f})")
    assert limits[0][0]<116000000<limits[1][0] and limits[1][1]<limits[0][1]<116000000
    print("T1 single-mode global minima certified; a real cosine contributes one quarter to the positive doubled Fourier coefficient.")



class Poly:
    """F_p[u,v,e] truncated at total radial degree 4 and e-degree 2."""
    prime=109
    def __init__(self, terms=0):
        if isinstance(terms,dict):
            self.t={k:int(v)%self.prime for k,v in terms.items() if v%self.prime}
        else:
            self.t={(0,0,0):int(terms)%self.prime} if terms%self.prime else {}

    def __add__(self,other):
        if not isinstance(other,Poly):
            other=Poly(other)
        out=self.t.copy()
        for k,c in other.t.items():
            out[k]=out.get(k,0)+c
        return Poly(out)
    __radd__=__add__

    def __neg__(self):
        return Poly({k:-c for k,c in self.t.items()})

    def __sub__(self,other):
        return self+(-other)

    def __rsub__(self,other):
        return (-self)+other

    def __mul__(self,other):
        if not isinstance(other,Poly):
            return Poly({k:c*other for k,c in self.t.items()})
        out={}
        for (i,j,h),c in self.t.items():
            for (k,l,g),b in other.t.items():
                if i+j+k+l<=4 and h+g<=2:
                    key=(i+k,j+l,h+g)
                    out[key]=out.get(key,0)+c*b
        return Poly(out)
    __rmul__=__mul__

    def du(self):
        return Poly({(i-1,j,h):i*c for (i,j,h),c in self.t.items() if i})

    def dv(self):
        return Poly({(i,j-1,h):j*c for (i,j,h),c in self.t.items() if j})

    def toroidal(self,d):
        return Poly({k:d*k[2]*c for k,c in self.t.items() if k[2]})


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),Poly())


def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))


def one_monomial(i,j,h):
    return Poly({(i,j,h):1})


def disk_reference(prime,c,d,t,b30,shear,mean,w,p):
    """Raw squared metric and pressure MDE on the unit circular reference."""
    def frac(x,y): return (x*pow(y,-1,prime))%prime
    u=one_monomial(1,0,0); v=one_monomial(0,1,0); q=u*u+v*v
    B=1+u+(mean+c)*u*u+(mean-c)*v*v+b30*u*u*u+t*u*v*v
    H=1-p*q
    beta=frac(-4*p,w)*v+frac(p*(3-4*c),w)*u*v
    # Independent equilibrium MDE, including the mean choice of G4.
    g4=frac(-p*(frac(3,2)-2*mean-p)-shear*w,2)
    deriv_profiles=-2*p+(4*g4+2*shear*w)*q
    mde=w*(u*beta.dv()-v*beta.du())*B*B-deriv_profiles*B*B-2*p*H
    assert all(i+j>2 for i,j,e in mde.t)
    return u,v,B*B,H,beta,w+shear*q,w,d%prime


def physical_rows(ref,shape,axis):
    u,v,B2,H,beta,omega,I2,d=ref
    k1,t1,k2,t2=axis
    e=one_monomial(0,0,1)
    k=1+k1*e+k2*e*e; tau=t1*e+t2*e*e
    # Exact first-order area and strength; independent Y1u is solved from A,C.
    xyz=[(1-k1*e+(k1*k1-k2)*e*e)*u,k*v,Poly()]
    for (coord,i,j,h),x in shape.items():
        xyz[coord]+=one_monomial(i,j,h)*x
    X,Y,Z=xyz
    tangent=(X.toroidal(d)+k*Z-tau*Y,Y.toroidal(d)+tau*X,1+Z.toroidal(d)-k*X)
    eu=tuple(z.du() for z in xyz); ev=tuple(z.dv() for z in xyz)
    D=tuple(z+omega*(u*b-v*a) for z,a,b in zip(tangent,eu,ev))
    # Multiplication by B² is a unit change of rows since B0=1.
    return {'J':dot(cross(eu,ev),tangent)*B2-H,
            'S':dot(D,D)*B2-H*H,
            'A':dot(D,eu)*B2-H*(beta*u-I2*v),
            'C':dot(D,ev)*B2-H*(beta*v+I2*u)}


def row_keys(n):
    return [(label,n-offset-j,j) for label,offset in [('J',1),('S',0),('A',0),('C',0)]
            for j in range(n-offset+1)]


def shape_keys(n,h):
    transverse=[(coord,n-j,j,h) for coord in (0,1) for j in range(n+1)] if n>=2 else []
    return transverse+[(2,n+1-j,j,h) for j in range(n+2)]


def elimination(matrix,p):
    """Return reduced rows, pivot columns and the elementary row multiplier."""
    a=[row[:] for row in matrix]; n=len(a)
    trans=[[int(i==j) for j in range(n)] for i in range(n)]
    piv=[]
    for col in range(len(a[0])):
        r=len(piv)
        choice=next((i for i in range(r,n) if a[i][col]%p),None)
        if choice is None: continue
        a[r],a[choice]=a[choice],a[r]; trans[r],trans[choice]=trans[choice],trans[r]
        inv=pow(a[r][col],-1,p)
        for arr in (a,trans): arr[r]=[x*inv%p for x in arr[r]]
        for i in range(n):
            if i!=r and a[i][col]:
                mul=a[i][col]
                for arr in (a,trans): arr[i]=[(x-mul*y)%p for x,y in zip(arr[i],arr[r])]
        piv.append(col)
    return a,piv,trans


def system(ref,h,shape,axis,coefficients,keys):
    def evaluate(values):
        sx=shape.copy(); ax=axis[:]
        for k,x in zip(coefficients,values):
            if isinstance(k,int): ax[k]+=x
            else: sx[k]=sx.get(k,0)+x
        rows=physical_rows(ref,sx,ax)
        return [rows[tag].t.get((i,j,h),0) for tag,i,j in keys]
    p=Poly.prime
    zeros=[0]*len(coefficients); source=evaluate(zeros); columns=[]
    for j in range(len(zeros)):
        trial=zeros.copy(); trial[j]=1
        columns.append([(x-y)%p for x,y in zip(evaluate(trial),source)])
    mat=[list(row) for row in zip(*columns)]; rhs=[-x%p for x in source]
    # Independently reconstruct a multi-coefficient input and test affine dependence.
    test=list(range(2,2+len(coefficients)))
    assert evaluate(test)==[(sum(a*b for a,b in zip(row,test))+x)%p for row,x in zip(mat,source)]
    return mat,rhs


def solve_consistent(mat,rhs,p):
    rows,piv,_=elimination([r+[b] for r,b in zip(mat,rhs)],p)
    n=len(mat[0]); assert piv==list(range(n))
    return [row[-1] for row in rows[:n]]


def witness(p,c,imag,*,mode,make_reference):
    Poly.prime=p
    ref=make_reference(p,c,imag); shape={}; axis=[0]*4
    for n in (1,2,3):
        coeffs=shape_keys(n,0)
        mat,rhs=system(ref,0,shape,axis,coeffs,row_keys(n))
        shape.update(zip(coeffs,solve_consistent(mat,rhs,p)))
    all_rows=sum((row_keys(n) for n in (1,2,3)),[])
    raw=physical_rows(ref,shape,axis)
    assert all(not raw[tag].t.get((i,j,0),0) for tag,i,j in all_rows)
    print(f'F_{p}, c={c}, i={imag}: original constant-reference rows J,S,A,C = 0')
    for h in (1,2):
        # Include the independent Y1u coefficient. No use of a sigma formula.
        geom=[(1,1,0,h)]+sum((shape_keys(n,h) for n in (1,2,3)),[])
        coeffs=geom+[2*h-2,2*h-1]
        mat,rhs=system(ref,h,shape,axis,coeffs,all_rows)
        reduced,piv,trans=elimination(mat,p); n=len(coeffs); rank=len(piv)
        augmented=elimination([r+[b] for r,b in zip(mat,rhs)],p)[1]
        print(f'  amplitude e^{h} at mode {mode*h}: unknowns={n}, rows={len(mat)}, rank={rank}, augmented rank={len(augmented)}')
        if h==1:
            assert rank==n-1 and len(augmented)==rank and not any(rhs)
            # Positive Fourier radial displacement 1 gives delta curvature m²-1.
            normalized=mat+[[0]*len(geom)+[1,0]]; right=rhs+[mode**2-1]
            solution=solve_consistent(normalized,right,p)
            shape.update(zip(geom,solution)); axis[:2]=solution[-2:]
            raw=physical_rows(ref,shape,axis)
            assert all(not raw[tag].t.get((i,j,1),0) for tag,i,j in all_rows)
            print(f'    unique normalized first-order axis polarization (k1,tau1)={axis[:2]}; every raw coefficient vanishes')
        else:
            assert rank==n and len(augmented)==rank+1
            for vector in trans[rank:]:
                pairing=sum(x*y for x,y in zip(vector,rhs))%p
                if pairing: break
            else: raise AssertionError('no inconsistent row found')
            assert all(sum(x*y for x,y in zip(vector,col))%p==0 for col in zip(*mat))
            print('    left null vector by (n; J,S,A,C; increasing v-power):',vector)
            print('    lambda^T L = zero row; lambda^T rhs mod p =',pairing)
    return rank



def decreasing_circle(prime, c, imag):
    def frac(a, b):
        return (a * pow(b, -1, prime)) % prime

    assert (imag**2 + 1) % prime == 0
    quartic = 448084224*c**4 + 1358477568*c**3 + 1140122592*c**2 + 592728528*c + 195597617
    assert quartic % prime == 0
    t = frac(-63*c**3,16) - frac(571*c**2,64) + frac(20077*c,16128) + frac(3808717,1354752)
    b30 = frac(7056*c**2 + 61992*c - 1764*t + 54373,5292)
    shear = frac(-(5292*c**2 + 8127*c + 5513),2646)
    return disk_reference(prime,c,2*imag,t,b30,shear,frac(661,252),frac(1,3),frac(-1,7))



def potential_identity():
    R,z=s.symbols('R z',positive=True); k=s.Symbol('s')  # s=m²
    V=s.Function('V')(R,z)
    def lap(f): return f.diff(R,2)+f.diff(R)/R+f.diff(z,2)-k*f/R**2
    D=R*V.diff(R)+k*V
    def T(f): return R**2*(f.diff(R,2)+f.diff(z,2))-R*f.diff(R)+k*f
    # Inhomogeneous identity; checking the source as well prevents checking
    # the asserted identity by assuming any of its compatibility consequences.
    source=R**2*(k*lap(V)+R*lap(V).diff(R))
    assert s.expand(T(D)-2*k*(k-1)*V-source)==0
    g=s.Function('g')(R,z)
    W=R**3*(g.diff(R,2)+g.diff(z,2))+R**2*g.diff(R)+(k-1)*R*g
    assert s.expand(T(R*g)-W)==0
    # The potential-gauge substitution also recovers PH's vacuum equation and QA row.
    P=-R*V
    assert s.expand(R**2*(P.diff(R,2)-P.diff(R)/R+P.diff(z,2))-(k-1)*P+R**3*lap(V))==0
    assert s.expand((k-1)*P+R*P.diff(R)+R*D)==0

    x,y=s.symbols('x y'); names=s.symbols('g20 g11 g02 g30 g21 g12 g03')
    A,B,C,D3,E,F,H=names
    jet=A*x**2+B*x*y+C*y**2+D3*x**3+E*x**2*y+F*x*y**2+H*y**3
    radius=1+x
    Wjet=radius**3*(jet.diff(x,2)+jet.diff(y,2))+radius**2*jet.diff(x)+(k-1)*radius*jet
    at_axis={x:0,y:0}
    # At g(axis)=0, R*V_R=-s V, so the radial displacement F=V_R/d
    # equals W/(2(s-1)) at the unit circle. Vertical G=-W_Z/(2s(s-1)).
    assert Wjet.subs(at_axis)==2*(A+C)
    assert Wjet.diff(y).subs(at_axis)==2*(E+3*H)+B
    # Vanishing lower jets are necessary for these order-specific bounds.
    print('vacuum gauge Phi=phi_geo+eps V exp(im phi_geo), G=1, I=0, p constant')
    print('d=i*m,s=m², F=V_R/d,Gaxis=V_Z/d at R=1; g=delta|B|=-(R V_R+s V)/(d R) in Boozer labels')
    print('identity for harmonic V: 2*s*(s-1)*V=-d*[R³(g_RR+g_ZZ)+R²*g_R+(s-1)*R*g]')
    print('PH vacuum equation and QA constraint recovered identically with P=-R V')
    print('g0=g1=0: g20+g02=(s-1)*F, g21+3*g03+g11/2=-s*(s-1)*Gaxis. If g2=0 then F=0.')
    print('For every integer |m|>=2, QA through cubic implies F=Gaxis=0. m=0 and |m|=1 are outside these divisions.')


def sharp_norms():
    """Single-order optima and the intermediate two-row joint estimate."""
    grams=[]
    for n,covector,norm2 in [(2,[1,0,1],4),(3,[0,1,0,3],32)]:
        def moment(i,j):
            j=i+j
            if j%2: return 0
            return s.factorial2(2*n-j-1)*s.factorial2(j-1)/s.factorial2(2*n)
        gram=s.Matrix(n+1,n+1,moment); row=s.Matrix([covector])
        assert (row*gram.inv()*row.T)[0]==norm2
        grams.append(gram)
    # Complex-amplitude RMS² on the unit meridional circle in each radial
    # degree. The lower-degree mixed coefficient contributes 2 to the second
    # row's squared dual norm, and parity eliminates the cross-covariance.
    metric=s.diag(*grams)
    rows=s.Matrix([[1,0,1,0,0,0,0],[0,s.Rational(1,2),0,0,1,0,3]])
    covariance=rows*metric.inv()*rows.T
    assert covariance==s.diag(4,34)
    weighted_inverse=metric.inv()*rows.T*covariance.inv()
    assert rows*weighted_inverse==s.eye(2)
    assert weighted_inverse.T*metric*weighted_inverse==s.diag(s.Rational(1,4),s.Rational(1,34))
    assert s.Rational(4**2,34)>s.Rational(1,4)
    print('Intermediate two-row estimate (see vacuum_joint for the three-row optimum).')
    print('two rows: coefficients (g20,g11,g02; g30,g21,g12,g03), H Q^-1 H^* = diag(4,34)')
    print('g0=g1=0: ||g2||²+||g3||² >= (s-1)²*(|F|²/4+s²*|Gaxis|²/34)')
    print('all |m|>=2: joint coefficient RMS >= (s-1)/2*norm(F,Gaxis) >= 3/2*norm(F,Gaxis); dimensionless unit-axis metric')
    # A harmonic V can be solved by its analytic Cauchy data f(R)=V(R,0),
    # h(R)=V_Z(R,0). V_ZZ=-L_s V fixes all higher Taylor coefficients.
    # Below, Taylor only the necessary jets at x=R-1=0, keeping s symbolic.
    x,z,k,d,F,G=s.symbols('x Z s d F G',nonzero=True); R=1+x
    def dp(poly,j): return s.expand(poly).coeff(x,j)
    def truncated_radial_action(poly,j):
        pr=poly.diff(x); p2=pr.diff(x)
        return sum(x**t*(dp(p2,t)+sum((-1)**h*dp(pr,t-h) for h in range(t+1))
                          -k*sum((-1)**h*(h+1)*dp(poly,t-h) for h in range(t+1)))
                   for t in range(j+1))
    def power(a,n): return sum(s.prod(a-h for h in range(j))*x**j/s.factorial(j) for j in range(n+1))
    # Realizers can be superposed mode by mode; choose separate even/odd data.
    for n,pure_vertical in [(2,False),(3,True)]:
        if pure_vertical:
            h=d*G*power(-k,3)+d*k*(k-1)*G*x**3/12
            V=z*h-z**3*truncated_radial_action(h,1)/6
            expected=-k*(k-1)*G*(x*x*z+z**3)/4
        else:
            f=-d*F*power(-k,3)/k-d*(k-1)*F*x**3/6
            V=f-z**2*truncated_radial_action(f,1)/2
            expected=(k-1)*F*(x*x+z*z)/2
        # g=-[V_R+s V/R]/d. Retain degrees <=n; equality also checks g_lower=0.
        strength=-(V.diff(x)+k*V*sum((-x)**j for j in range(n+1)))/d
        poly=s.Poly(s.expand(strength-expected),x,z)
        for (j,l),coeff in poly.terms():
            if j+l<=n: assert s.cancel(coeff)==0
    print('sharp single-mode RMS bounds: ||g2|| >= (m²-1)|F|/2; if g2=0 then ||g3|| >= m²(m²-1)|Gaxis|/sqrt(32)')
    print('even realizer: V(R,0)=-d*F*R^(-s)/s-d*(s-1)*F*(R-1)^3/6, V_Z(R,0)=0')
    print('odd realizer: V(R,0)=0, V_Z(R,0)=d*Gaxis*R^(-s)+d*s*(s-1)*Gaxis*(R-1)^3/12')
    print('harmonic Cauchy extension near R=1 attains the respective coefficient bound; lower |B| jets vanish exactly')


def unreduced_check():
    """Independent exact checks from the physical disk Jacobian, metric and one-form.

    This separate implementation uses no scalar-potential jet or PH equations.
    It solves for free Y1u and every shape unknown through Z4. No omega division.
    """
    for p,imag in [(109,33),(113,15)]:
        Poly.prime=p; assert (imag*imag+1)%p==0
        u=one_monomial(1,0,0); v=one_monomial(0,1,0); B=1+u+u*u+u*u*u
        # R=1-u, Z=(1-u)v; |B|=1/(1-u), the unit inward-normal disk chart.
        # Its physical toroidal flux area form dR dZ/R has absolute Jacobian 1.
        shape={(1,1,1,0):-1}; axis=[0]*4
        for m in (2,3,4):
            ref=(u,v,B*B,Poly(1),Poly(),Poly(),0,(m*imag)%p)
            raw=physical_rows(ref,shape,axis)
            assert all(all(i+j>3 for i,j,h in x.t if h==0) for x in raw.values())
            ranks=[]
            for n in (2,3):
                keys=sum((row_keys(j) for j in range(1,n+1)),[])
                geom=[(1,1,0,1)]+sum((shape_keys(j,1) for j in range(1,n+1)),[])
                cols=geom+[0,1]  # arbitrary kappa and torsion increments
                mat,rhs=system(ref,1,shape,axis,cols,keys)
                assert not any(rhs)
                rank=len(elimination(mat,p)[1]); ranks.append((rank,len(cols)))
                if n==2:
                    # The remaining null direction admits unit torsion but zero curvature.
                    sol=solve_consistent(mat+[[0]*len(geom)+[0,1]],rhs+[1],p)
                    assert sol[-2:]==[0,1] and rank==len(cols)-1
                else:
                    assert rank==len(cols)
            print(f'F_{p}, m={m}: raw (rank,unknowns) r²={ranks[0]}, r³={ranks[1]}; quadratic kernel (k1,tau1)=(0,1), cubic kernel trivial')



def vacuum_joint():
    s, F, G = sp.symbols("s F G", real=True)
    # U=V/d has Cauchy data U(R,0)=f, U_Z(R,0)=h. Entries are ordinary
    # Taylor coefficients at R=1. These lower coefficients set g0=g1=0.
    f3, f4, h2, h3 = free = sp.symbols("f3 f4 h2 h3")
    x, z = sp.symbols("x z")
    f = -F/s + F*x - (s+1)*F*x**2/2 + f3*x**3 + f4*x**4
    h = G - s*G*x + h2*x**2 + h3*x**3

    def trunc(expr, order):
        return sum(v*x**j for (j,), v in sp.Poly(expr, x).terms() if j <= order)

    def radial(poly, order):
        rinv = sum((-x)**i for i in range(order+1))
        return trunc(poly.diff(x, 2) + rinv*poly.diff(x) - s*rinv**2*poly, order)

    # Maxwell recursively fixes the z^2,z^3,z^4 coefficients.
    lf = radial(f, 2)
    U = f + z*h - z**2*lf/2 - z**3*radial(h, 1)/6 + z**4*radial(lf, 0)/24
    g = sp.Poly(-U.diff(x)-s*sum((-x)**i for i in range(4))*U, x, z)
    assert all(g.coeff_monomial(x**(n-j)*z**j) == 0 for n in (0, 1) for j in range(n+1))
    jets = sp.Matrix([g.coeff_monomial(x**(n-j)*z**j) for n in (2, 3) for j in range(n+1)])
    rows = sp.Matrix([[1, 0, 1, 0, 0, 0, 0], [0, sp.S.Half, 0, 0, 1, 0, 3],
                      [4, 0, 3, 3, 0, 1, 0]])
    data = (s-1)*sp.Matrix([F, -s*G, -s*F])
    assert (rows*jets-data).applyfunc(sp.expand) == sp.zeros(3, 1)
    # Derivatives of g20,g30,g11,g21 determine all four free Cauchy data.
    pivot = jets.jacobian(free)[[0, 3, 1, 4], :].det()
    assert sp.factor(pivot) == 72
    assert rows.rank() == 3

    def gram(n):
        def entry(i, j):
            k = i+j
            if k % 2:
                return 0
            return sp.factorial2(k-1)*sp.factorial2(2*n-k-1)/sp.factorial2(2*n)
        return sp.Matrix(n+1, n+1, entry)
    W = sp.diag(gram(2), gram(3))
    cov = rows*W.inv()*rows.T
    best = W.inv()*rows.T*cov.inv()*data
    assert (rows*best-data).applyfunc(sp.expand) == sp.zeros(3, 1)
    cost = sp.factor((data.T*cov.inv()*data)[0])
    radial_squared = sp.factor(cost.subs({F: 1, G: 0}))
    vertical_squared = sp.factor(cost.subs({F: 0, G: 1}))
    assert sp.factor(cost - F**2*radial_squared - G**2*vertical_squared) == 0
    assert sp.factor(radial_squared-vertical_squared-(s-1)**2*(28*s+83)/136)==0
    assert vertical_squared.subs(s,4)==sp.Rational(144,34)
    assert sp.factor(vertical_squared-s**2*(s-1)**2/34)==0
    print("Vacuum unit-displacement sharp joint lower bound 12/sqrt(34), attained at |m|=2 in vertical polarization.")
    # Verify attainment by substituting the optimal harmonic Cauchy data.
    conditions = (jets-best)[[0, 3, 1, 4], :]
    cauchy = sp.solve(conditions, free, dict=True)[0]
    assert (jets.subs(cauchy)-best).applyfunc(sp.factor) == sp.zeros(7, 1)
    print("s=m^2; g0=g1=0; coefficient order (20,11,02,30,21,12,03).")
    print("Joint physical constraint matrix:", rows.tolist())
    print("Joint RHS = (s-1)*(F,-s*G,-s*F); harmonic Cauchy pivot =", pivot)
    print("Dual Gram:", cov.tolist())
    print("Sharp joint RMS squared = A*|F|^2+B*|G|^2")
    print("A =", radial_squared, "; B =", vertical_squared)
    print("Physical Gram minimizer reproduced by analytic Cauchy data; PASS")



class Differential:
    """A constant and directional derivatives in the two independent axis inputs."""
    def __init__(self,b,k,t):
        self.b,self.k,self.t=b,k,t

    def __getitem__(self,index):
        if index != 0:
            raise IndexError(index)
        return self

    def __add__(self,y):
        if isinstance(y,Differential):
            return Differential(self.b+y.b,self.k+y.k,self.t+y.t)
        return Differential(self.b+y,self.k,self.t)

    __radd__=__add__

    def __neg__(self):
        return Differential(-self.b,-self.k,-self.t)

    def __sub__(self,y):
        return self+(-y)

    def __rsub__(self,y):
        return -self+y

    def __mul__(self,y):
        if isinstance(y,Differential):
            return Differential(self.b*y.b,self.k*y.b+self.b*y.k,self.t*y.b+self.b*y.t)
        return Differential(self.b*y,self.k*y,self.t*y)

    __rmul__=__mul__

    def __pow__(self,n):
        if n==0:
            return self*0+1
        if n==1:
            return self
        derivative=n*exact_power(self.b,n-1)
        return Differential(exact_power(self.b,n),derivative*self.k,derivative*self.t)

    def __truediv__(self,y):
        if isinstance(y,Differential):
            return self*(y**(-1))
        return Differential(self.b/y,self.k/y,self.t/y)

    def __rtruediv__(self,y):
        return self**(-1)*y



def coefficients():
    field = sp.QQ.frac_field("a", "w")
    R,d,p,c,t,b,y,h,s,j,l,f,g = ring("d,p,c,t,b,y,h,s,j,l,f,g", field)
    a,w = map(R.ground_new, field.gens)
    zero,one = R.zero,R.one
    current = w*(1+a**4)/(2*a**2)
    # Each complete input column is multiplied by d to clear the Riccati pole.
    kap = Differential(one,d,zero)
    tau = Differential(zero,zero,d)
    sigma = Differential(zero,-2*w*(1-a**4),-2*a**2)

    def derivative(v):
        return Differential(zero,d*v.k,d*v.t)

    out = qs_kernel(kap,tau,sigma,derivative,length=one,eta=a,omega=w,
          iota2=h,I2=current,p2=p,b2=(b+c,2*s,b-c),b3=(y,j,t,l),I4=f,p4=g,
          stack=tuple)
    assert out[0].b == out[0].k == out[0].t == zero
    return R,d,a,w,out[1:]


def degree_support(poly):
    return sorted({mon[0] for mon in poly})


def even_part(poly):
    """Even projection in d before undoing the common column factor d²."""
    return poly.ring.from_dict({mon:v for mon,v in poly.items() if mon[0] % 2 == 0})


def coefficient_denominators(polys):
    """Every reduced coefficient denominator is a rational multiple of a^i w^j."""
    exps = set()
    for poly in polys:
        for v in poly.values():
            den = v.denom
            assert len(den) == 1
            exps.update(den.keys())
    return tuple(max(x[j] for x in exps) for j in (0,1))


def completed_example(rows, d, raw):
    """Exhibit actual poles even *after* all three circular constant equations."""
    a,w,p,c,t,b,y,h,s,j,l,f,g = sp.symbols("a w p c t b y h s j l f g")
    # Distinct, nonzero symmetry-breaking and high-profile parameters.
    values = {a:sp.Integer(2),w:sp.Rational(1,3),p:-sp.Rational(1,7),
              c:0,t:0,s:sp.Rational(1,2),j:1,l:-1,f:1,g:-2}
    base = [sp.cancel(row.b.as_expr().subs(values)) for row in rows]
    values[b], = sp.solve(base[0],b)
    solved = sp.solve([e.subs(b,values[b]) for e in base[1:]],(y,h),dict=True)
    assert len(solved)==1
    values.update(solved[0])
    assert all(e.subs(values)==0 for e in base)
    residues = [sp.cancel(q.coeff_wrt(d,1).as_expr().subs(values)) for q in raw]
    assert all(residue.is_Rational and residue!=0 for residue in residues)
    print("Exact compatible asymmetric example: a=2, w=1/3, p=-1/7, c=t=0,"
          " s=1/2, j=1, l=-1, I4=1, p4=-2.")
    print("B20,b30,iota2 =",tuple(values[key] for key in (b,y,h)))
    print("Laurent residues [d^-1](Ga,Gb) =",tuple(residues))


def t3_constant_pivots(R,a,w,rows):
    """Do the constant solves before choosing any of the ten parameters."""
    d,p,c,t,b,y,h,sine,odd1,odd3,i4,p4=R.gens
    e2,ed,ea = (row.b for row in rows)
    alpha=e2.diff(b)
    gamma=[[z.diff(var) for var in (y,h)] for z in (ed,ea)]
    assert alpha==2*w*(a**4-3)/a**3
    assert gamma==[[6*w*(a**4-2)/a**3,(a**4+3)/a**2],
                   [6*w/a**3,(3*a**4+1)/a**2]]
    A,B=gamma[0]; C,D=gamma[1]
    det=A*D-B*C
    assert det==6*w*(3*a**8-6*a**4-5)/a**5
    rhs0=e2.compose(b,R.zero)
    assert e2==alpha*b+rhs0 and not any(e2.diff(v) for v in (y,h,odd1,t,odd3,i4,p4))
    bsol=(-rhs0).quo_ground(alpha.LC)
    rhs=[]
    for row,(coeff_y,coeff_h) in zip((ed,ea),gamma):
        const=row.compose({y:R.zero,h:R.zero})
        assert row==const+coeff_y*y+coeff_h*h
        rhs.append(-const.compose(b,bsol))
    ysol=(D*rhs[0]-B*rhs[1]).quo_ground(det.LC)
    hsol=(A*rhs[1]-C*rhs[0]).quo_ground(det.LC)
    assert all(not q.compose({b:bsol,y:ysol,h:hsol}) for q in (e2,ed,ea))
    assert all(not q.diff(v) for q in (bsol,ysol,hsol) for v in (odd1,odd3,p4))
    print("T3 A10 universal constant equations: verified affine pivots, three exact back-substitutions.")
    print("alpha=2w(a^4-3)/a^3; det Gamma=6w(3a^8-6a^4-5)/a^5.")

def t3_full_degree():
    R,d,a,w,rows = coefficients()
    t3_constant_pivots(R,a,w,rows)
    M = [(v.k,v.t) for v in rows]
    G = [M[0][1]*k-M[0][0]*t for k,t in M[1:]]  # d²(Ga,Gb).
    print("Fourier support of d*(K,T) row by row:",[list(map(degree_support,v)) for v in M])
    assert [degree_support(g) for g in G] == [list(range(1,9)),[1,2,3,4,5,6,8]]
    print("Unscaled Ga(d),Gb(d) Fourier powers:",
          [[i-2 for i in degree_support(v)] for v in G])
    common = 8*w*(a**4-1)**2/a**7
    assert G[0].coeff_wrt(d,8)==2*(1+a**4)*common
    assert G[1].coeff_wrt(d,8)==common
    print("[d^6] Ga=16 w (a^4-1)^2 (1+a^4)/a^7; [d^6] Gb=8 w (a^4-1)^2/a^7.")
    print("For all six row entries and both minors, coefficient-denominator "
          "exponents in (a,w) bounded coordinatewise by",
          coefficient_denominators([col for row in M for col in row]+G))
    completed_example(rows,d,G)
    ga,gb = [even_part(v).exquo(d**2) for v in G]
    H = ga-2*(1+a**4)*gb
    assert degree_support(ga)==degree_support(gb)==[0,2,4,6]
    assert degree_support(H)==[0,2,4]
    print("For real data and d=i*m, common resonance implies G(d)=G(-d)=0 "
          "in each minor. Even Ga,Gb have degrees 6,6. Even H=Ga_even-2(1+a^4)Gb_even has degree 4.")
    # d,p,c,t,b,y,h,s,j,l,f,g are the ordered ring variables. Setting
    # only the three sine/odd coefficients to zero leaves I4,p4 independent.
    def symmetric(v):
        return R.from_dict({mon:u for mon,u in v.items() if not any(mon[7:10])})

    def five_parameter(v):
        return R.from_dict({mon:u for mon,u in v.items() if not any(mon[7:])})

    for v,q in zip(G,(ga,gb)):
        assert symmetric(v)==symmetric(even_part(v))==symmetric(q)*d**2
        assert degree_support(symmetric(q))==[0,2,4,6]
        assert five_parameter(v)==five_parameter(q)*d**2
    print("At s=j=l=0 with I4,p4 algebraically independent, the full seven-parameter "
          "minors are even ordinary polynomials supported on {0,2,4,6}.")
    print("With I4=p4=0 as well, both even minors coincide with the original "
          "five-parameter minors, including the origin and leading coefficients.")
    print("Q(d) at doubled frequency: first-order columns have at worst d^-1, "
          "v=d²(B,-A) is O(d), sigma1=O(1), sigma2=O(d^-1). "
          "Forced quadratic column at worst d^-1 by multiplication and "
          "differentiation of the raw regular-base jets. Hence d³Q is polynomial.")
    print("In quotients by monic Ga_even or H with nonzero constant term, d is "
          "invertible and the unchanged Laurent Q may be used. The resultant with "
          "Gb_even+Q is sufficient for physical imaginary frequencies on real data.")

def t3_response(a, w, pressure, c, t, freq, i4, p4, sine, odd1, odd3):
    """Complete the constant circle, then evaluate its first and second jets."""
    one, zero = freq**0, freq*0
    current = w*(one+a**4)/(2*a**2)
    def rows(mean,b30,shear,d,k1=zero,t1=zero):
        s1 = -(2*w*(one-a**4)*k1+2*a**2*t1)/d
        s2 = -(w*s1**2+(10*w*a**4-6*a**2*current)*k1**2-4*a**2*k1*t1)/(2*d)
        out = qs_kernel(Jet(one,k1,zero),Jet(zero,t1,zero),Jet(zero,s1,s2),
                        lambda q:Jet(zero,d*q.b,2*d*q.c),length=one,eta=a,omega=w,
                        iota2=shear,I2=current,p2=pressure,I4=i4,p4=p4,
                        b2=(mean+c,2*sine,mean-c),b3=(b30,odd1,t,odd3),stack=tuple)
        assert not any((out[0].a,out[0].b,out[0].c))
        return out[1:]
    alpha = 2*w*(a**4-3)/a**3
    mean = -rows(zero,zero,zero,freq)[0].a/alpha
    r2,ra,rb = (q.a for q in rows(mean,zero,zero,freq))
    assert not r2
    A,B = 6*w*(a**4-2)/a**3,(a**4+3)/a**2
    C,D = 6*w/a**3,(3*a**4+1)/a**2
    pivot=A*D-B*C
    b30,shear=(B*rb-D*ra)/pivot,(C*ra-A*rb)/pivot
    def evaluate(d,k,torsion):
        result=rows(mean,b30,shear,d,k,torsion)
        assert all(not q.a for q in result)
        return result
    def columns(d):
        return [[q.b for q in evaluate(d,k,torsion)] for k,torsion in ((one,zero),(zero,one))]
    K,T=columns(freq)
    return evaluate,columns,K,T


def t3_witness_curve(a,w,p):
    """Recover the characteristic-zero real resonances and rational t(c) at m=2."""
    from sympy.polys.rings import ring
    R,cc,tt=ring('c,t',sp.QQ_I)
    a,w,p,d = (R.ground_new(sp.QQ_I.convert(v)) for v in (a,w,p,2*sp.I))
    zero=R.zero
    _,_,k,z=t3_response(a,w,p,cc,tt,d,zero,zero,zero,zero,zero)
    a1,a2=(z[0]*k[j]-k[0]*z[j] for j in (1,2))
    c,t=cc.as_expr(),tt.as_expr()
    a1,a2=(sp.Poly(h.as_expr(),t) for h in (a1,a2))
    assert a1.degree()==a2.degree()==1
    u,v=a1.all_coeffs()
    s0,t0=a2.all_coeffs()
    pivot=sp.Poly(u,c,domain=sp.QQ)
    # u*t+v=s0*t+t0=0. The scalar pivot is invertible in the quartic.
    P=sp.Poly(u*t0-s0*v,c,domain=sp.QQ).monic()
    solved=(-sp.Poly(v,c,domain=sp.QQ)*pivot.invert(P)).rem(P)
    assert P.degree()==4 and P.is_irreducible and P.count_roots(-sp.oo,sp.oo)==2
    assert (sp.Poly(s0,c)*solved+sp.Poly(t0,c)).rem(P).is_zero
    return P,solved


def t3_mod_blocks(prime,parameters):
    from sympy.polys.fields import field
    R,d=field('d',sp.GF(prime))
    a,w,p,c,t,i4,p4,sine,odd1,odd3=(R(k) for k in parameters)
    evaluate,columns,k,z=t3_response(a,w,p,c,t,d,i4,p4,sine,odd1,odd3)
    ga,gb=(z[0]*k[j]-k[0]*z[j] for j in (1,2))
    forced=evaluate(d,d**2*z[0],-d**2*k[0])
    assert not forced[0].b
    k2,t2=columns(2*d)
    return d,ga,gb,det3(k2,t2,[q.c for q in forced])


def t3_laurent(value,prime):
    """Return the normalized polynomial numerator and exact d-pole order."""
    d=sp.Symbol('d')
    (((power,),coefficient),)=value.denom.items()
    inv=pow(int(coefficient),-1,prime)
    return sp.Poly.from_dict({k:int(v)*inv for k,v in value.numer.items()},(d,),modulus=prime),power


def t3_even(value,prime):
    num,pole=t3_laurent(value,prime)
    even={}
    for (j,),v in num.terms():
        if (j-pole)%2==0:
            assert j>=pole
            even[(j-pole,)]=v
    return sp.Poly.from_dict(even,num.gens,modulus=prime)


def t3_norm(modulus,base,forcing,prime):
    d=sp.Symbol('d')
    g=modulus.monic()
    assert g.eval(0)%prime
    inverse=sp.Poly(d,d,modulus=prime).invert(g)
    def reduce_laurent(value):
        v,k=t3_laurent(value,prime)
        return (v*inverse**k).rem(g)
    total=(base+reduce_laurent(forcing)).rem(g) if isinstance(base,sp.Poly) else (reduce_laurent(base)+reduce_laurent(forcing)).rem(g)
    return int(g.resultant(total))%prime


def t3_certificates():
    def reduce_scalar(x,p):
        a,b=sp.Rational(x).as_numer_denom()
        return int(a)*pow(int(b),-1,p)%p
    R=sp.Rational
    data6=(R(4,5),R(2,7),-R(1,9))
    data4=(1,R(1,3),-R(1,7))
    curves=[t3_witness_curve(*data) for data in (data6,data4)]
    for prime,roots,expected in ((73,(8,14),(61,19,67)),(113,(42,59),(8,26,69))):
        for k,((P,tpoly),settings,cv,dimension) in enumerate(zip(curves,(data6,data4),roots,(6,4))):
            assert not reduce_scalar(P.eval(cv),prime) and reduce_scalar(P.diff().eval(cv),prime)
            params=[reduce_scalar(v,prime) for v in (*settings,cv,tpoly.eval(cv),0,0,0,0,0)]
            d,ga,gb,force=t3_mod_blocks(prime,params)
            e,b=t3_even(ga,prime),t3_even(gb,prime)
            g=e if dimension==6 else e-2*(1+params[0]**4)*b
            # At these real algebraic witnesses the A7 and A10 minors agree.
            assert t3_laurent(ga,prime)==(e,0) and t3_laurent(gb,prime)==(b,0)
            common=g.gcd(b)
            assert g.degree()==dimension and common==sp.Poly(sp.Symbol('d')**2+4,sp.Symbol('d'),modulus=prime)
            q,pole=t3_laurent(force,prime)
            assert pole==0 and q.rem(common).degree()==0
            qroot=int(q.rem(common).LC())%prime
            norm=t3_norm(g,b,force,prime)
            assert norm==expected[k] and qroot!=0
            print(f'T3 A7 and A10 characteristic-zero resonant witness, F_{prime}: degree={dimension}, c={cv}, t={params[4]}, Q at d²=-4: {qroot}, norm={norm}')
        # Here odd coefficients, I4 and p4 are all present; the raw degree-7
        # chart uses the full Gb, not its even part.
        params=[reduce_scalar(v,prime) for v in (*data6,3,5,1,2,1,3,2)]
        d,ga,gb,force=t3_mod_blocks(prime,params)
        g,k=t3_laurent(d*ga,prime)
        other,l=t3_laurent(d*gb,prime)
        assert k==l==0 and g.degree()==7 and g.eval(0)%prime and g.gcd(other).degree()==0
        assert t3_laurent(gb,prime)[1]==1
        even,b=t3_even(ga,prime),t3_even(gb,prime)
        h=even-2*(1+params[0]**4)*b
        assert (even.degree(),b.degree(),h.degree())==(6,6,4)
        assert t3_norm(g,gb,force,prime)==expected[2]
        print(f'T3 A10 off-slice raw full-Gb quotient, F_{prime}: degrees 7/6/4; norm={expected[2]}')


def bridge_check():
    """Pull back the exact forms and independently test the quartic order accounting."""
    u,v,q0,G,I,N,w,B,beta=sp.symbols('u v B0 G I N iota B beta',nonzero=True)
    du,dv,dphi=sp.symbols('du dv dphi')
    q=u*u+v*v
    disk=sp.Matrix([[q0*u,q0*v],[-v/q,u/q]])
    assert sp.factor(disk.det())==q0
    dpsi,dchi=disk*sp.Matrix([du,dv])
    cov=(G+N*I)*dphi+I*dchi+beta*dpsi
    assert sp.cancel(cov.subs({du:-(w-N)*v,dv:(w-N)*u,dphi:1}))==G+w*I
    ps,th,ph=coords=sp.symbols('psi theta phi')
    cur,gg,pressure,iota=(sp.Function(n)(ps) for n in ('I','G','p','iota'))
    bet=sp.Function('beta')(*coords)
    h=gg+iota*cur
    covs=(bet,cur,gg)
    constr=(0,B**2*iota/h,B**2/h)
    force=[sum(constr[j]*(sp.diff(covs[k],coords[j])-sp.diff(covs[j],coords[k])) for j in range(3))
           for k in range(3)]
    mde=bet.diff(ph)+iota*bet.diff(th)-gg.diff(ps)-iota*cur.diff(ps)-pressure.diff(ps)*h/B**2
    assert force[1:]==[0,0] and sp.cancel((force[0]-pressure.diff(ps))*h/B**2-mde)==0
    # A_t^j, U_t^j below are arbitrary vector coefficients; the e-valuation
    # is the homogeneous transverse degree. Only D_0 contracts quartic shape
    # derivatives at degree 3. J up to degree 2 sees no quartic unknowns.
    L=sp.Symbol('L',positive=True)
    def vec(tag,j):
        return sp.Matrix(sp.symbols(' '.join(f'{tag}{j}{i}' for i in range(3))))
    eu=[vec('U',i) for i in range(4)]
    ev=[vec('V',i) for i in range(4)]
    tangent=[sp.Matrix([0,0,L])]+[vec('T',i) for i in range(1,4)]
    D=[tangent[0]]+[vec('D',i) for i in range(1,4)]
    Q=sp.Matrix([sum(sp.Symbol(f'{name}{i}')*u**i*v**(4-i) for i in range(5)) for name in ('X','Y','Z')])
    E,F=eu.copy(),ev.copy()
    E[3]+=Q.diff(u); F[3]+=Q.diff(v)
    def jac(k,A,B):
        return sum(A[i].cross(B[j]).dot(tangent[k-i-j]) for i in range(k+1) for j in range(k+1-i))
    assert all(jac(k,E,F)==jac(k,eu,ev) for k in range(3))
    # D changes first at degree four, including the helical angular derivative.
    assert sp.expand(u*Q.diff(v)[0]-v*Q.diff(u)[0]).as_poly(u,v).total_degree()==4
    def one_form(k,A):
        return sum(D[i].dot(A[k-i]) for i in range(k+1))
    Au=sp.expand(one_form(3,E)-one_form(3,eu))
    Av=sp.expand(one_form(3,F)-one_form(3,ev))
    assert sp.expand(Au-L*Q[2].diff(u))==sp.expand(Av-L*Q[2].diff(v))==0
    assert sp.expand(Av.diff(u)-Au.diff(v))==0
    # Exact unperturbed toroidal vacuum, in regular disk coordinates.
    R=1-u
    e_u,e_v,velocity=sp.Matrix([1,-v,0]),sp.Matrix([0,R,0]),sp.Matrix([0,0,R])
    assert e_u.cross(e_v).dot(velocity)==velocity.dot(velocity)==R**2
    assert velocity.dot(e_u)==velocity.dot(e_v)==0
    print('Bridge: Jacobian, B-flat transport, radial force MDE, cancellation of arbitrary quartic X/Y/Z in the disk curl, and exact toroidal vacuum verified.')


def verify_t3_bridge():
    t3_certificates()
    bridge_check()


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled (omit -O).")
    print(f"Local QS certificate audit; SymPy {sp.__version__}, Python {sys.version.split()[0]}.")
    pressure_resultants()
    for prime,root,imag in ((73,14,27),(113,59,15)):
        witness(prime,root,imag,mode=2,make_reference=decreasing_circle)
    field_response_check()
    m2_intervals(global_bound())
    potential_identity()
    sharp_norms()
    unreduced_check()
    vacuum_joint()
    t3_full_degree()
    verify_t3_bridge()
    elapsed=monotonic()-START
    print(f"PASS. wall={elapsed:.3f} s; one process.")
    if resource is not None:
        peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        rss_bytes=peak if sys.platform=="darwin" else 1024*peak
        print(f"OS process peak RSS={rss_bytes} bytes.")


if __name__=="__main__":
    main()
