"""Experiment S5: conformal perturbations of the sup metric on the quadrant complex.

Every king move between quadrant points p, p' costs  (c(p) + c(p')) / 2,  where c is a
function of the two depths (u, v), symmetric in u and v and the same in every quadrant.
So the metric is invariant, lies between the sup metric and (1 + kappa) times it, and is
monotone on products (it is the sup metric times a positive function).

Two kinds of c:

  corridor   c = 1 on a self-similar zigzag (and its mirror image), c = 1 + kappa elsewhere.
             The zigzag joins the ray point at depth L^k to the ray point at depth L^(k-1)
             of the other ray.  Here a deeper point can be dearer than a shallower one.

  monotone   c is nonincreasing in each depth ("deeper is never dearer"), for several
             choices of profile.

For x on a ray at depth rho we report the spread of its nearest axis points and of the
nearest-point projection of the ball about x that just misses the axis.
Run with `uv run python -m thin_part_sim.s5`.
"""
import heapq
import math
import random

from .common import log
from .s4 import make_nbrs as sup_nbrs

BASE = 100
LAMBDA = 8


def corridor_set(top):
    z = {(1, 0), (0, 1)}
    w = LAMBDA
    while w <= top:
        w1 = w // LAMBDA
        half = w // 2
        pts = [(w - i, i) for i in range(half + 1)]
        pts += [(half - i, w1 + round((half - w1) * (half - i) / half)) for i in range(1, half + 1)]
        for a, b in pts:
            z.add((a, b))
            z.add((b, a))
        w *= LAMBDA
    return z


def profiles(kappa, top):
    rng = random.Random(1)
    steps = sorted(rng.random() for _ in range(40))
    def staircase(t):  # a random nonincreasing step function from 1 down to 0
        return 1.0 - sum(1 for s in steps if s * top < t) / len(steps)
    return {
        "monotone: 1 + k exp(-min(u,v)/5)": lambda u, v: 1 + kappa * math.exp(-min(u, v) / 5),
        "monotone: 1 + k (1+u+v)^(-0.3)": lambda u, v: 1 + kappa * (1 + u + v) ** -0.3,
        "monotone: 1 + k exp(-(u+v)/40)": lambda u, v: 1 + kappa * math.exp(-(u + v) / 40),
        "monotone: random decreasing steps": lambda u, v: 1 + kappa * staircase(u) * staircase(v),
    }


def build(rho, c, J=5):
    base = sup_nbrs(rho + 2, J, 0.0, lambda t: 0.0)

    def cap(j):  # far quadrants are only reached at small depth; keep the graph small
        return max(16, rho // 4 ** max(0, min(abs(j), abs(j + 1))))

    def cval(x):
        return 1.0 if x[0] == 0 else c(x[2], x[3])

    def nbrs(x):
        cx = cval(x)
        out = []
        for w, _ in base(x):
            if w[0] == 1 and max(w[2], w[3]) > cap(w[1]):
                continue
            out.append((w, round(BASE * (cx + cval(w)) / 2)))
        return out

    return nbrs


def measure(nbrs, rho, J=5):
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
        for w, cst in nbrs(x):
            nd = d + cst
            old = dist.get(w, math.inf)
            if nd < old:
                dist[w], lo[w], hi[w] = nd, lo[x], hi[x]
                heapq.heappush(heap, (nd, w))
            elif nd == old:
                lo[w], hi[w] = min(lo[w], lo[x]), max(hi[w], hi[x])
    x = (1, 0, rho, 0)
    bd = {x: 0}
    heap = [(0, x)]
    mx, mn = -math.inf, math.inf
    while heap:
        d, y = heapq.heappop(heap)
        if d > bd[y]:
            continue
        mx, mn = max(mx, lo[y]), min(mn, hi[y])
        for w, cst in nbrs(y):
            nd = d + cst
            if nd < dist[x] and nd < bd.get(w, math.inf):
                bd[w] = nd
                heapq.heappush(heap, (nd, w))
    return dist[x] / BASE, hi[x] - lo[x], max(0, mx - mn)


if __name__ == "__main__":
    kappa = 0.5
    rhos = [LAMBDA, LAMBDA**2, LAMBDA**3]
    log(f"corridor metric, kappa = {kappa}, scale factor {LAMBDA}")
    for rho in rhos:
        z = corridor_set(rho)
        d, near, spread = measure(build(rho, lambda u, v: 1.0 if (u, v) in z else 1 + kappa), rho)
        log(f"    depth {rho:4d}: distance to axis {d:8.2f} (ratio {d / rho:.4f}); "
            f"nearest axis points spread over {near}; ball-projection spread {spread}")
    for name in profiles(kappa, 1):
        log(name.replace("k", "kappa", 1) if False else name)
        for rho in rhos:
            c = profiles(kappa, rho)[name]
            d, near, spread = measure(build(rho, c), rho)
            log(f"    depth {rho:4d}: distance to axis {d:8.2f} (ratio {d / rho:.4f}); "
                f"nearest axis points spread over {near}; ball-projection spread {spread}")
    log("done")
