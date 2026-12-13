"""Independent periodic first-order BVP on the published vacuum axis.

Only the final comparison uses the reference solver's magnetic surface data.
Solve in cylindrical azimuth t, with d(varphi)/dt = speed/L.
"""
import numpy as np
from scipy.integrate import solve_bvp
from scipy.interpolate import CubicSpline
from lower_orders import REFERENCE, reference_axis


def solve(points):
    period = np.pi  # two field periods and zero QA helicity
    nodes = np.linspace(0, period, points)
    speed, kappa, tau = reference_axis(nodes)
    L = np.mean(speed[:-1])
    data = np.stack((speed, kappa, tau))
    data[:, -1] = data[:, 0]
    geometry = CubicSpline(nodes, data, bc_type="periodic", axis=1)

    def rhs(t, sigma, iota):
        speed, kappa, tau = geometry(t)
        a2 = (0.64/kappa)**2
        return -(speed/L)*(iota[0]*(1+sigma**2+a2**2)+2*L*a2*tau)

    def boundary(left, right, iota):
        return np.array([left[0], right[0]])

    mesh = np.linspace(0, period, 51)
    result = solve_bvp(rhs, boundary, mesh, np.zeros((1, len(mesh))),
                       p=[-0.25], tol=1e-10, max_nodes=15000)
    if not result.success:
        raise RuntimeError(result.message)
    return result


def main():
    with np.load(REFERENCE, allow_pickle=False) as reference:
        sigma = reference['121_sigma']
        iota = reference['121_iota'].item()
    phi = np.arange(len(sigma))*np.pi/len(sigma)
    print("Independent Riccati BVP, sigma(0)=sigma(pi)=0, positive G and flux")
    print("axis interpolation points     iota0        |iota-QSC|    max|sigma-QSC|")
    for points in (129, 257, 513):
        solution = solve(points)
        error = np.max(np.abs(solution.sol(phi)[0]-sigma))
        delta = abs(solution.p[0]-iota)
        print(f"{points:9}              {solution.p[0]:+.11f}  {delta:.3e}     {error:.3e}")
    if delta > 1e-8 or error > 1e-7:
        raise AssertionError("independent BVP and reference fixture disagree")


if __name__ == "__main__":
    main()
