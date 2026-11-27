"""Numerical test of Conjecture G on N_{1,3} (with the slice-size proxy).

Chart: (tau, rho) with tau in the upper half-plane (shape of the triple) and rho >= 0;
the configuration is c * e^rho * shape(tau).  The region rho >= 0 plays the role of the
set where the one-sided curve delta is not short.

w is a point on the optimal closed path of psi in the slice rho = 0, x_n = psi^n w, and
y is a point with the same psi-progress as w.  We compute shortest paths inside rho >= 0
and report the defect

    D_n = n * tau_c + d(w, y) - d(x_n, y),

the amount by which the route through w fails to be shortest.  Conjecture G (with gate w)
says D_n stays bounded as n grows.

Usage: uv run python -m thin_part_sim.finsler_gate <which y: out|side|both> <n>
"""
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

from .common import log
from .finsler_path import OUT, TAU_T, curve_length, geodesic, mobius, norm_sym

C = 0.3
PER_PERIOD = 8
TAIL = 6


def modular_lambda(tau, depth=0):
    """lambda(tau), reduced with lambda(tau + 1) = lambda / (lambda - 1), lambda(-1/tau) = 1 - lambda."""
    if depth > 200:
        raise RuntimeError("modular reduction did not terminate")
    if tau.real > 0.5:
        l = modular_lambda(tau - 1, depth + 1)
        return l / (l - 1)
    if tau.real < -0.5:
        l = modular_lambda(tau + 1, depth + 1)
        return l / (l - 1)
    if abs(tau) < 0.999:
        return 1 - modular_lambda(-1 / tau, depth + 1)
    q = np.exp(1j * np.pi * tau)
    n = np.arange(0, 12)
    th2 = 2 * np.sum(q ** ((n + 0.5) ** 2))
    th3 = 1 + 2 * np.sum(q ** (n[1:] ** 2))
    return (th2 / th3) ** 4


def shape(tau):
    u = np.array([0.0, 1.0, modular_lambda(complex(tau))])
    u = u - u.mean()
    return u / np.sqrt(np.sum(np.abs(u) ** 2))


def config(v):
    return C * np.exp(v[2]) * shape(v[0] + 1j * v[1])


def actual_tau(v, shift):
    """Nodes are stored as tau' with tau = M^shift(tau'), so that the variables stay well scaled."""
    return _iterate(v[0] + 1j * v[1], shift)


def segment(v0, v1, s0=0, s1=0):
    t0, t1 = actual_tau(v0, s0), actual_tau(v1, s1)
    return curve_length(lambda t: C * np.exp(v0[2] + t * (v1[2] - v0[2])) * shape(geodesic(t0, t1, t)), norm_sym)


def interpolate(a, b, k):
    ta, tb = a[0] + 1j * a[1], b[0] + 1j * b[1]
    out = []
    for i in range(k + 1):
        t = geodesic(ta, tb, i / k)
        out.append([t.real, t.imag, a[2] + (b[2] - a[2]) * i / k])
    return out


def shortest(nodes, shifts, label, maxiter=60):
    """Shortest path in rho >= 0 with the given endpoints; `nodes` is the initial polygon."""
    nodes = np.array(nodes, dtype=float)
    m = len(nodes) - 1
    it = [0]
    seg = lambda y, k: segment(y[k], y[k + 1], shifts[k], shifts[k + 1])

    def fg(flat):
        y = nodes.copy()
        y[1:-1] = flat.reshape(-1, 3)
        base = np.array([seg(y, k) for k in range(m)])
        grad = np.zeros((m - 1, 3))
        for k in range(1, m):
            for j in range(3):
                h = 1e-4 * (y[k, 1] if j < 2 else 1.0)  # steps scaled to the hyperbolic metric
                yy = y.copy()
                yy[k, j] += h
                grad[k - 1, j] = (seg(yy, k - 1) + seg(yy, k) - base[k - 1] - base[k]) / h
        it[0] += 1
        log(f"    {label}: evaluation {it[0]:3d}, length {base.sum():.6f}")
        return float(base.sum()), grad.ravel()

    # keep the nodes in a bounded part of the chart: a trial step into a cusp makes the
    # configuration degenerate and the norm computation extremely slow
    bounds = [(-4.5, 1.0), (0.2, 6.0), (0.0, 1.5)] * (m - 1)
    r = minimize(fg, nodes[1:-1].ravel(), jac=True, method="L-BFGS-B", bounds=bounds,
                 options={"maxiter": maxiter, "ftol": 1e-9, "gtol": 1e-6})
    y = nodes.copy()
    y[1:-1] = r.x.reshape(-1, 3)
    return r.fun, y


def main(which, n):
    loop = np.load(OUT / f"path_c{C}.npy")
    w = np.array([loop[8, 0], loop[8, 1], 0.0])  # near the top of the axis
    tw = w[0] + 1j * w[1]
    ys = {"out": np.array([w[0], w[1], 0.8]),              # same shape, cluster 2.2 times larger
          "side": np.array([w[0], w[1] * np.e, 0.0]),      # perpendicular to the axis, Teichmuller distance 1/2
          "both": np.array([w[0], w[1] * np.e, 0.5])}
    y = ys[which]
    tau_c = float(open(OUT / "slice_0.3.log").read().split("translation length in the slice ")[1].split(";")[0])
    if n == 0:
        path = interpolate(w, y, TAIL)
        d, _ = shortest(path, [0] * len(path), f"d(w, y), y={which}")
        log(f"RESULT y={which} n=0: d(w, y) = {d:.6f}")
        return
    # one period of the optimal loop, from psi(w) back to w, in the frame of the first period
    nodes = [loop[k, 0] + 1j * loop[k, 1] for k in range(16)]
    period = ([tw] + nodes[9:] + [mobius(t) for t in nodes[:8]] + [mobius(tw)])[::16 // PER_PERIOD][::-1]
    period = [[t.real, t.imag, 0.0] for t in period]
    if n == 1:
        path = period + interpolate(w, y, TAIL)[1:]
        shifts = [0] * len(path)
    else:  # warm start: one more period, then the shortest path found for n - 1
        prev = np.load(OUT / f"gate_{which}_{n - 1}.npz")
        path = period[:-1] + [list(p) for p in prev["nodes"]]
        shifts = [n - 1] * (len(period) - 1) + list(prev["shifts"])
    d0 = sum(segment(np.array(path[k]), np.array(path[k + 1]), shifts[k], shifts[k + 1]) for k in range(len(path) - 1))
    log(f"y={which} n={n}: initial path has length {d0:.6f} with {len(path) - 1} segments (n * tau_c = {n * tau_c:.6f})")
    d, opt = shortest(path, shifts, f"d(x_{n}, y), y={which}")
    np.savez(OUT / f"gate_{which}_{n}.npz", nodes=opt, shifts=np.array(shifts))
    log(f"RESULT y={which} n={n}: d(x_n, y) = {d:.6f}; initial path {d0:.6f}")


def _iterate(tau, k):
    for _ in range(k):
        tau = mobius(tau)
    return tau


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))
