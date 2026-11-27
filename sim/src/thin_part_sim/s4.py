"""Experiment S4: can an invariant, (1+kappa)-close, monotone metric fail to be contracting?

The quadrant complex of common.py, with a perturbed cost.  In the quadrant Q_j with depths
(u, v) of the disjoint curves (gamma_j, gamma_{j+1}), a king move (du, dv) costs

    max( f(v) |du| ,  f(u) |dv| )  +  kappa_diag * min(|du|, |dv|),
    f(t) = 1 + kappa * g(t),   g(0) = 1.

With --diag, kappa_diag = 0.25: moving both coordinates at once stays dearer than the sup
at every depth (the flats are not asymptotically sup-metric flats).

So lowering a curve is dearer by the factor f(depth of the other curve): the other curve
acts as a *helper*, and descending is cheaper when the helper is deep.  The cost is
  - invariant under the symmetries of the complex,
  - between the sup metric and (1 + kappa) times it,
  - monotone: moving both coordinates costs at least as much as moving either alone.

Variants of g:
  none      g = 0            the sup metric
  uniform   g = 1            every descent taxed equally (a rescaling)
  exp       g = e^(-t)       tax decays exponentially in the helper's depth
  power     g = 1/(1+t)      tax decays slowly in the helper's depth

For x on the ray of gamma_0 at depth rho we report the diameter of its set of nearest
axis points, and the spread of the nearest-point projection over the ball about x that
just misses the axis.  Run with `uv run python -m thin_part_sim.s4`.
"""
import heapq
import math
import sys

from .common import log

BASE = 100
G = {
    "none": lambda t: 0.0,
    "uniform": lambda t: 1.0,
    "exp": lambda t: math.exp(-t),
    "power": lambda t: 1.0 / (1.0 + t),
}


def make_nbrs(U, J, kappa, g, kappa_diag=0.0):
    f = [1.0 + kappa * g(t / 2.0) for t in range(2 * U + 3)]  # f at half-integers, indexed by 2t

    def cost(u, v, a, b):  # move (u, v) -> (a, b) inside one quadrant
        du, dv = abs(a - u), abs(b - v)
        return round(BASE * (max(f[v + b] * du, f[u + a] * dv) + kappa_diag * min(du, dv)))

    def nbrs(x):
        if x[0] == 0:
            t = x[1]
            out = [((0, s, 0, 0), BASE) for s in (t - 1, t + 1) if -J <= s <= J]
            out.append(((1, t, 1, 0), round(BASE * f[0])))
            return out
        _, j, u, v = x
        out = []
        if v >= 1:
            for du in (-1, 0, 1):
                for dv in (-1, 0, 1):
                    a, b = u + du, v + dv
                    if (du or dv) and a <= U and b <= U and (a or b):
                        tgt = (1, j + 1, b, 0) if a == 0 else (1, j, a, b)
                        if -J <= tgt[1] <= J:
                            out.append((tgt, cost(u, v, a, b)))
        else:
            for du in (-1, 0, 1):          # in Q_j, coordinates (u, 0)
                for dv in (0, 1):
                    a = u + du
                    if (du or dv) and a <= U and (a or dv):
                        tgt = (1, j + 1, 1, 0) if a == 0 else (1, j, a, dv)
                        if -J <= tgt[1] <= J:
                            out.append((tgt, cost(u, 0, a, dv)))
            if j - 1 >= -J:                # in Q_{j-1}, coordinates (0, u)
                for db in (-1, 0, 1):
                    b = u + db
                    if 0 <= b <= U:
                        out.append(((1, j - 1, 1, b), cost(0, u, 1, b)))
            if u == 1:
                out.append(((0, j, 0, 0), round(BASE * f[0])))
        return out

    return nbrs


def to_axis(nbrs, J):
    dist, lo, hi = {}, {}, {}
    heap = []
    for t in range(-J, J + 1):
        x = (0, t, 0, 0)
        dist[x], lo[x], hi[x] = 0, t, t
        heap.append((0, x))
    heapq.heapify(heap)
    while heap:
        d, x = heapq.heappop(heap)
        if d > dist[x]:
            continue
        for w, c in nbrs(x):
            nd = d + c
            old = dist.get(w, math.inf)
            if nd < old:
                dist[w], lo[w], hi[w] = nd, lo[x], hi[x]
                heapq.heappush(heap, (nd, w))
            elif nd == old:
                lo[w], hi[w] = min(lo[w], lo[x]), max(hi[w], hi[x])
    return dist, lo, hi


def ball(nbrs, x, radius, lo, hi):
    dist = {x: 0}
    heap = [(0, x)]
    mx, mn = -math.inf, math.inf
    while heap:
        d, y = heapq.heappop(heap)
        if d > dist[y]:
            continue
        mx, mn = max(mx, lo[y]), min(mn, hi[y])
        for w, c in nbrs(y):
            nd = d + c
            if nd < radius and nd < dist.get(w, math.inf):
                dist[w] = nd
                heapq.heappush(heap, (nd, w))
    return max(0, mx - mn)


def run(variant, rho, kappa=0.5, J=7, kappa_diag=0.0):
    nb = make_nbrs(rho + 2, J, kappa, G[variant], kappa_diag)
    dist, lo, hi = to_axis(nb, J)
    x = (1, 0, rho, 0)
    return dist[x] / BASE, hi[x] - lo[x], ball(nb, x, dist[x], lo, hi)


if __name__ == "__main__":
    rhos = [16, 32, 64, 128, 256] + ([512] if "--big" in sys.argv else [])
    kd = 0.25 if "--diag" in sys.argv else 0.0
    log(f"extra cost of simultaneous motion (persisting at all depths): {kd}")
    for variant in G:
        log(f"tax on descent: {variant}")
        for rho in rhos:
            d, near, spread = run(variant, rho, kappa_diag=kd)
            log(f"    depth {rho:4d}: distance to axis {d:8.2f} (ratio {d / rho:.4f}); "
                f"nearest axis points spread over {near}; ball-projection spread {spread}")
    log("done")
