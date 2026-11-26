"""Experiment S2: an actual path metric with taxed coordinates.

On top of the quadrant complex we add, over each closed quadrant Q_k (k in
SLABS), a third coordinate p >= 0: progress of a mapping class psi_k supported
off gamma_k, gamma_{k+1} and a one-sided curve.  While p > 0 the point is
confined to Q_k, because every other gamma_j crosses the support of psi_k.

Two metrics on the same graph (king moves in (u, v, p)):
  d_T: every step costs 1 (sup metric);
  d_Y: a step that changes p costs 1 + kappa (psi-progress is slower when the
       one-sided curve is not allowed to get short).

For a grid of points x we compute, in each metric, the distance to the axis and
the spread of the closest-point projection over the open ball of that radius
around x.  Spread bounded independently of the height is strong contraction.
"""
import heapq
import math

from .common import log, quad_nbrs

BASE = 20  # integer cost of an untaxed step
SLABS = (-1, 0, 1)


def make_nbrs(U: int, P: int, J: int, tax: int):
    """Vertices: (0,t,0,0,0) axis; (1,j,u,v,0) quadrant; (2,k,u,v,p) slab over Q_k."""

    def lifts(k, a0, b0):
        res = []
        if k in SLABS:
            for da in (-1, 0, 1):
                for db in (-1, 0, 1):
                    a, b = a0 + da, b0 + db
                    if 0 <= a <= U and 0 <= b <= U and (a or b):
                        res.append(((2, k, a, b, 1), tax))
        return res

    def nbrs(x):
        kind = x[0]
        out = []
        if kind == 0:
            t = x[1]
            for s in (t - 1, t + 1):
                if -J <= s <= J:
                    out.append(((0, s, 0, 0, 0), BASE))
            out.append(((1, t, 1, 0, 0), BASE))
        elif kind == 1:
            _, j, u, v, _ = x
            for w in quad_nbrs(j, u, v, U):
                if -J <= w[0] <= J:
                    out.append(((1,) + w + (0,), BASE))
            if v == 0 and u == 1:
                out.append(((0, j, 0, 0, 0), BASE))
            out += lifts(j, u, v)
            if v == 0:
                out += lifts(j - 1, 0, u)
        else:
            _, k, u, v, p = x
            for da in (-1, 0, 1):
                for db in (-1, 0, 1):
                    a, b = u + da, v + db
                    if not (0 <= a <= U and 0 <= b <= U and (a or b)):
                        continue
                    if da or db:
                        out.append(((2, k, a, b, p), BASE))
                    if p + 1 <= P:
                        out.append(((2, k, a, b, p + 1), tax))
                    if p - 1 >= 1:
                        out.append(((2, k, a, b, p - 1), tax))
                    else:
                        out.append(((1, k + 1, b, 0, 0) if a == 0 else (1, k, a, b, 0), tax))
        return out

    return nbrs


def to_axis(nbrs, J: int):
    """Distance to the axis and interval of nearest axis points, for every vertex."""
    dist, lo, hi = {}, {}, {}
    heap = []
    for t in range(-J, J + 1):
        x = (0, t, 0, 0, 0)
        dist[x], lo[x], hi[x] = 0, t, t
        heap.append((0, x))
    heapq.heapify(heap)
    n = 0
    while heap:
        d, x = heapq.heappop(heap)
        if d > dist[x]:
            continue
        n += 1
        if n % 500_000 == 0:
            log(f"        ... {n:,} vertices settled")
        for w, c in nbrs(x):
            nd = d + c
            old = dist.get(w, math.inf)
            if nd < old:
                dist[w], lo[w], hi[w] = nd, lo[x], hi[x]
                heapq.heappush(heap, (nd, w))
            elif nd == old:
                lo[w], hi[w] = min(lo[w], lo[x]), max(hi[w], hi[x])
    return dist, lo, hi


def ball_spread(nbrs, x, radius: int, lo, hi) -> int:
    """Spread of the projection over the open ball B(x, radius), measured conservatively."""
    dist = {x: 0}
    heap = [(0, x)]
    max_lo, min_hi = -math.inf, math.inf
    while heap:
        d, y = heapq.heappop(heap)
        if d > dist[y]:
            continue
        max_lo, min_hi = max(max_lo, lo[y]), min(min_hi, hi[y])
        for w, c in nbrs(y):
            nd = d + c
            if nd < radius and nd < dist.get(w, math.inf):
                dist[w] = nd
                heapq.heappush(heap, (nd, w))
    return max(0, max_lo - min_hi)


def sample_points(H: int):
    pts = []
    for fu in (0, 0.25, 0.5, 0.75, 1):
        for fv in (0, 0.25, 0.5, 0.75, 1):
            for fp in (0, 0.5, 1, 1.5):
                u, v, p = round(fu * H), round(fv * H), round(fp * H)
                if u == 0 and v == 0:
                    continue
                if p >= 1:
                    pts.append((2, 0, u, v, p))
                else:
                    pts.append((1, 1, v, 0, 0) if u == 0 else (1, 0, u, v, 0))
    return pts


def run(H: int, kappa: float) -> list[dict]:
    U, P, J = 2 * H + 2, 2 * H + 2, 6
    pts = sample_points(H)
    rows = []
    for name, tax in (("T", BASE), ("Y", round(BASE * (1 + kappa)))):
        log(f"    H={H}: building distance-to-axis table for d_{name} ...")
        nb = make_nbrs(U, P, J, tax)
        dist, lo, hi = to_axis(nb, J)
        log(f"    H={H}: d_{name} table has {len(dist):,} vertices; scanning {len(pts)} balls")
        worst, worst_x = 0, None
        for i, x in enumerate(pts, 1):
            s = ball_spread(nb, x, dist[x], lo, hi)
            rows.append({"H": H, "metric": name, "u": x[2], "v": x[3], "p": x[4] if x[0] == 2 else 0,
                         "kind": x[0], "dist": dist[x] / BASE, "spread": s})
            if s > worst:
                worst, worst_x = s, x
            if i % 20 == 0 or i == len(pts):
                log(f"      d_{name}: {i:3d}/{len(pts)} balls, largest spread so far {worst}")
        log(f"    H={H}: d_{name} largest ball-projection spread = {worst} at {worst_x}")
    return rows
