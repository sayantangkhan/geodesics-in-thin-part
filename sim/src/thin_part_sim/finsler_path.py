"""Items 3 and 4: translation length of a reducible mapping class on a slice.

psi is the braid of (p1, p2, q) with matrix M = [[0, -1], [1, 4]] in PSL(2, Z).  It is
pseudo-Anosov on Z = disc minus {p1, p2, q}, swaps p1 and p2 and fixes q.  Its Teichmuller
translation length is log(2 + sqrt 3) = 1.31696.

The shape of the triple is the point (0, 1, lambda(tau)) of the Teichmuller space of the
four-punctured sphere, tau in the upper half-plane.  The *slice of size c* consists of the
configurations on RP^2 whose stereographic coordinates are c * (shape, centred and scaled
to unit root-sum-square).  Here c is a PROXY for the length of the one-sided curve delta
around the cluster: small c means delta is short.  It is not the hyperbolic length.

Item 3 (N_{1,3}): minimise the Teichmuller length of closed paths of psi inside the slice.
Item 4 (N_{1,4}): replace q by a pair of punctures at separation s * c and measure the
length of the lifted path, with the orientation of the pair optimised.

Usage: uv run python -m thin_part_sim.finsler_path slice <c>
       uv run python -m thin_part_sim.finsler_path pair <c> <s>
"""
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

from .common import log
from .finsler import Config, symmetric_config

OUT = Path(__file__).resolve().parents[2] / "out"
TAU_T = np.log(2 + np.sqrt(3))
SEGMENTS = 16


def modular_lambda(tau):
    q = np.exp(1j * np.pi * tau)
    n = np.arange(0, 40)
    th2 = 2 * np.sum(q ** ((n + 0.5) ** 2))
    th3 = 1 + 2 * np.sum(q ** (n[1:] ** 2))
    return (th2 / th3) ** 4


def mobius(tau):  # the action of M = [[0, -1], [1, 4]]
    return -1.0 / (tau + 4.0)


def axis_point(t):
    """Point of the axis of M at signed hyperbolic (curvature -1) arclength t from its top."""
    return -2.0 + np.sqrt(3) * (np.tanh(t) + 1j / np.cosh(t))


def shape(tau):
    u = np.array([0.0, 1.0, modular_lambda(tau)])
    u = u - u.mean()
    return u / np.sqrt(np.sum(np.abs(u) ** 2))


def initial_nodes():
    """Nodes on the Teichmuller geodesic, with tau_M = M(tau_0)."""
    ts = np.linspace(-TAU_T, TAU_T, SEGMENTS + 1)
    for sign in (1, -1):
        taus = axis_point(sign * ts)
        if abs(mobius(taus[0]) - taus[-1]) < 1e-9:
            return taus[:-1]
    raise RuntimeError("axis parametrisation does not match M")


GAUSS = ((0.5 - 0.5 / np.sqrt(3), 0.5), (0.5 + 0.5 / np.sqrt(3), 0.5))


def geodesic(t0, t1, t):
    """Point at fraction t of the hyperbolic geodesic from t0 to t1 in the upper half-plane."""
    w1 = (t1 - t0) / (t1 - np.conj(t0))
    r = abs(w1)
    if r < 1e-14:
        return t0
    w = w1 / r * np.tanh(t * np.arctanh(r))
    return (t0 - np.conj(t0) * w) / (1 - w)


def curve_length(curve, norm, h=1e-5):
    """Length of t -> curve(t), t in [0, 1], by two-point Gauss quadrature of the norm."""
    return sum(wt * norm(curve(t), (curve(t + h) - curve(t - h)) / (2 * h)) for t, wt in GAUSS)


def norm_four(lam, lamdot):
    c = 0.5 + 3j
    pts = np.array([-1 / c, 1 / (1 - c), 1 / (lam - c), 0.0])
    vel = np.array([0, 0, -lamdot / (lam - c) ** 2, 0])
    return Config(pts).norm(vel)


def norm_sym(x, xdot):
    cfg, wd = symmetric_config(x, xdot)
    return cfg.norm(wd, starts=1)


def pair_config(x, s, theta):
    d = 0.5 * s * np.exp(1j * theta)
    return np.array([x[0], x[1], x[2] - d, x[2] + d])


class Loop:
    """A closed path with nodes y[k] (k = 0..M-1); node M is close(y[0]).
    `segment(v0, v1)` returns the length of the piece between two consecutive nodes."""

    def __init__(self, close, segment):
        self.close, self.segment = close, segment

    def seg_len(self, y, k):
        nxt = y[k + 1] if k + 1 < len(y) else self.close(y[0])
        return self.segment(y[k], nxt)

    def length_and_grad(self, flat, shape_, free, h=1e-4):
        y = flat.reshape(shape_)
        m = len(y)
        segs = np.array([self.seg_len(y, k) for k in range(m)])
        grad = np.zeros_like(y)
        for k in range(m):
            for j in free:
                yy = y.copy()
                yy[k, j] += h
                grad[k, j] = sum(self.seg_len(yy, i) - segs[i] for i in ((k - 1) % m, k)) / h
        return float(segs.sum()), grad.ravel()

    def optimise(self, y0, label, free, reference, bounds=None, maxiter=40):
        shape_ = y0.shape
        it = [0]

        def fg(flat):
            f, g = self.length_and_grad(flat, shape_, free)
            it[0] += 1
            log(f"    {label}: evaluation {it[0]:3d}, length {f:.6f}  (ratio to reference {f / reference:.5f})")
            return f, g

        r = minimize(fg, y0.ravel(), jac=True, method="L-BFGS-B", bounds=bounds,
                     options={"maxiter": maxiter, "ftol": 1e-9, "gtol": 1e-6})
        return r.x.reshape(shape_), r.fun


def tau_of(v):
    return v[0] + 1j * v[1]


def close_tau(v):
    t = mobius(tau_of(v))
    out = np.array(v, dtype=float)
    out[0], out[1] = t.real, t.imag
    return out


def run_slice(c):
    taus = initial_nodes()
    nodes = list(taus) + [mobius(taus[0])]
    l4 = sum(curve_length(lambda t, k=k: modular_lambda(geodesic(nodes[k], nodes[k + 1], t)), norm_four)
             for k in range(SEGMENTS))
    log(f"check: Teichmuller length of the geodesic in T(S_0,4): {l4:.6f} (exact {TAU_T:.6f})")

    def segment(v0, v1):
        return curve_length(lambda t: c * shape(geodesic(tau_of(v0), tau_of(v1), t)), norm_sym)

    y0 = np.stack([taus.real, taus.imag], axis=1)
    loop = Loop(close_tau, segment)
    y, best = loop.optimise(y0, f"slice c={c}", free=(0, 1), reference=TAU_T)
    np.save(OUT / f"path_c{c}.npy", y)
    log(f"RESULT slice c={c}: translation length in the slice {best:.6f}; tax kappa = {best / TAU_T - 1:.5f}")

    # is it optimal to stay on the boundary of the slice?  allow each node a size c * e^rho, rho >= 0
    def segment3(v0, v1):
        return curve_length(lambda t: c * np.exp(v0[2] + t * (v1[2] - v0[2]))
                            * shape(geodesic(tau_of(v0), tau_of(v1), t)), norm_sym)

    y3 = np.concatenate([y, np.zeros((SEGMENTS, 1))], axis=1)
    bounds = [(None, None), (None, None), (0.0, 2.0)] * SEGMENTS
    y3, best3 = Loop(close_tau, segment3).optimise(y3, f"slice c={c}, size free above c", free=(0, 1, 2),
                                                   reference=TAU_T, bounds=bounds, maxiter=8)
    log(f"RESULT slice c={c}: with size allowed to grow, length {best3:.6f}, largest growth rho = {y3[:, 2].max():.4f}")


def run_pair(c, s):
    y = np.load(OUT / f"path_c{c}.npy")

    def base_segment(v0, v1):
        return curve_length(lambda t: c * shape(geodesic(tau_of(v0), tau_of(v1), t)), norm_sym)

    base = sum(Loop(close_tau, base_segment).seg_len(y, k) for k in range(SEGMENTS))
    log(f"pinched (N_1,3) length of the path: {base:.6f}")

    def segment(v0, v1):  # nodes are (Re tau, Im tau, theta)
        return curve_length(lambda t: pair_config(c * shape(geodesic(tau_of(v0), tau_of(v1), t)), s * c,
                                                  v0[2] + t * (v1[2] - v0[2])), norm_sym)

    loop = Loop(close_tau, segment)
    best = (np.inf, None)
    for th in (0.0, np.pi / 4, np.pi / 2, 3 * np.pi / 4):
        y3 = np.concatenate([y, np.full((SEGMENTS, 1), th)], axis=1)
        length = sum(loop.seg_len(y3, k) for k in range(SEGMENTS))
        log(f"    pair s={s}: constant orientation {th:.2f}: length {length:.6f}  (excess over pinched {length / base - 1:+.5f})")
        if length < best[0]:
            best = (length, y3)
    y3, opt = loop.optimise(best[1], f"pair c={c} s={s}, orientation free", free=(2,), reference=base, maxiter=6)
    log(f"RESULT pair c={c} s={s}: pinched {base:.6f}, with pair {opt:.6f}, excess {opt / base - 1:+.5f}")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    if sys.argv[1] == "slice":
        run_slice(float(sys.argv[2]))
    elif sys.argv[1] == "pair":
        run_pair(float(sys.argv[2]), float(sys.argv[3]))


def run_pair_free(c, separations=(0.3, 0.1, 0.03, 0.01, 0.003), theta=0.0):
    """Item 4, done properly: length of the optimal slice path when q is a puncture pair,
    with the internal motion of the pair (length and twist of beta) free at every instant.
    This is the integral of the quotient norm modulo the two internal directions."""
    y = np.load(OUT / f"path_c{c}.npy")
    nodes = [tau_of(v) for v in y] + [mobius(tau_of(y[0]))]
    internal = (np.array([0, 0, -0.5, 0.5]), np.array([0, 0, -0.5j, 0.5j]))

    def norm_free(x, xdot):
        cfg, wd = symmetric_config(x, xdot)
        extra = [symmetric_config(x, e)[1] for e in internal]
        return cfg.norm(wd, extra, starts=1)

    base = sum(curve_length(lambda t, k=k: c * shape(geodesic(nodes[k], nodes[k + 1], t)), norm_sym)
               for k in range(SEGMENTS))
    log(f"pinched (N_1,3) length of the optimal slice path, c={c}: {base:.6f}")
    for s in separations:
        total = 0.0
        for k in range(SEGMENTS):
            total += curve_length(lambda t, k=k: pair_config(c * shape(geodesic(nodes[k], nodes[k + 1], t)),
                                                             s * c, theta), norm_free)
        log(f"RESULT pair, internal motion free, c={c} s={s}: length {total:.6f}, excess over pinched {total / base - 1:+.5f}")


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "pairfree":
    run_pair_free(float(sys.argv[2]))
