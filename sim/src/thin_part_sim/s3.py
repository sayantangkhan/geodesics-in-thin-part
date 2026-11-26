"""Experiments S3: depth-dependent tax (item 2) and two taxed coordinates (item 6).

The model of s2.py, generalised.  Over the closed quadrant Q_0 there are up to two taxed
coordinates p, p2 >= 0 (progress of two commuting mapping classes supported off gamma_0
and gamma_1).  A king move in (u, v, p, p2) costs

    1  +  tax1(u, v) if p changes  +  tax2 if p2 changes,

so the taxes are paid on top of the sup metric.  tax1 may depend on the depths (u, v):
the Finsler computation found base motion slightly dearer at shallow depth.

For sample points we report (a) the spread of the closest-point projection over the ball
that just misses the axis, and (b) the smallest additive error K for which the hypotheses
of the Lean structure `TaxedExtension` hold, layer by layer.
Run with `uv run python -m thin_part_sim.s3`.
"""
import heapq
import math
from itertools import product

from .common import log, quad_nbrs

BASE = 20
AX = lambda t: (0, t, 0, 0, 0, 0)
QUAD = lambda j, u, v: (1, j, u, v, 0, 0)


def quad_of(a, b):  # the base vertex with Q_0-coordinates (a, b) != (0, 0)
    return QUAD(1, b, 0) if a == 0 else QUAD(0, a, b)


def make_nbrs(U, P, P2, J, tax1, tax2):
    """tax1(usum, vsum) -> int cost, tax2: int cost.  P = 0 or P2 = 0 disables a coordinate."""
    dps = [d for d in product((-1, 0, 1), repeat=2)]

    def slab_moves(u, v, p, p2):
        out = []
        for da in (-1, 0, 1):
            for db in (-1, 0, 1):
                a, b = u + da, v + db
                if not (0 <= a <= U and 0 <= b <= U and (a or b)):
                    continue
                t1 = tax1(u + a, v + b)
                for dp, dp2 in dps:
                    if not (da or db or dp or dp2):
                        continue
                    c, c2 = p + dp, p2 + dp2
                    if not (0 <= c <= P and 0 <= c2 <= P2):
                        continue
                    cost = BASE + (t1 if dp else 0) + (tax2 if dp2 else 0)
                    out.append((quad_of(a, b) if (c == 0 and c2 == 0) else (2, 0, a, b, c, c2), cost))
        return out

    def nbrs(x):
        kind = x[0]
        if kind == 2:
            return slab_moves(x[2], x[3], x[4], x[5])
        out = []
        if kind == 0:
            t = x[1]
            for s in (t - 1, t + 1):
                if -J <= s <= J:
                    out.append((AX(s), BASE))
            out.append((QUAD(t, 1, 0), BASE))
            return out
        _, j, u, v, _, _ = x
        for w in quad_nbrs(j, u, v, U):
            if -J <= w[0] <= J:
                out.append((QUAD(*w), BASE))
        if v == 0 and u == 1:
            out.append((AX(j), BASE))
        coords = (u, v) if j == 0 else ((0, u) if (j == 1 and v == 0) else None)
        if coords is not None:  # in the closure of Q_0: may start taxed progress
            out += [m for m in slab_moves(coords[0], coords[1], 0, 0) if m[0][0] == 2]
        return out

    return nbrs


def to_axis(nbrs, J):
    dist, lo, hi = {}, {}, {}
    heap = []
    for t in range(-J, J + 1):
        dist[AX(t)], lo[AX(t)], hi[AX(t)] = 0, t, t
        heap.append((0, AX(t)))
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


def dijkstra(nbrs, x, radius=math.inf):
    dist = {x: 0}
    heap = [(0, x)]
    while heap:
        d, y = heapq.heappop(heap)
        if d > dist[y]:
            continue
        for w, c in nbrs(y):
            nd = d + c
            if nd < radius and nd < dist.get(w, math.inf):
                dist[w] = nd
                heapq.heappush(heap, (nd, w))
    return dist


def over_q0(y):
    return y[0] == 2 or (y[0] == 1 and (y[1] == 0 or (y[1] == 1 and y[3] == 0)))


def near_q0(base, J, margin):
    """Base vertices within `margin` steps of the closure of Q_0 (multi-source search)."""
    seen = {}
    heap = []
    for x in to_axis(base, J)[0]:
        if over_q0(x):
            seen[x] = 0
            heap.append((0, x))
    heapq.heapify(heap)
    while heap:
        d, x = heapq.heappop(heap)
        if d > seen[x]:
            continue
        for w, c in base(x):
            if d + c <= margin * BASE and d + c < seen.get(w, math.inf):
                seen[w] = d + c
                heapq.heappush(heap, (d + c, w))
    return set(seen)


def analyse(name, ext, base, base_of, J, pts, margin=0):
    """Ball spread in `ext`, and the Lean hypotheses of `ext` over `base`.  The confinement
    region is everything over the `margin`-neighbourhood of the closure of Q_0."""
    hX, lo, hi = to_axis(ext, J)
    h0, _, _ = to_axis(base, J)
    region = near_q0(base, J, margin)
    worst = 0
    k_lip = k_tax = 0.0
    for i, x in enumerate(pts, 1):
        ball = dijkstra(ext, x, hX[x])
        s = max(lo[y] for y in ball) - min(hi[y] for y in ball)
        worst = max(worst, s)
        dY = dijkstra(ext, x)
        bx = base_of(x)
        d0 = dijkstra(base, bx)
        for y, d in dY.items():
            by = base_of(y)
            k_lip = max(k_lip, d0[by] - d)
            if y[0] != 2 and y not in region and hX[x] > d:
                k_tax = max(k_tax, (hX[x] - h0[bx]) - (d - d0[by]))
        if i % 10 == 0 or i == len(pts):
            log(f"      {name}: {i:3d}/{len(pts)} points; largest ball spread {worst}; "
                f"error in base_lipschitz {k_lip / BASE:.2f}, in tax {k_tax / BASE:.2f}")
    k = max(k_lip, k_tax / 2) / BASE
    log(f"    {name}: largest ball-projection spread {worst}; Lean hypotheses hold with K = {k:.2f}")
    return worst, k


def depth_tax(kappa, kappa1):
    def tax1(usum, vsum):
        return round(BASE * (kappa + kappa1 * (2.0 ** (-usum / 4) + 2.0 ** (-vsum / 4))))
    return tax1


def run_depth_dependent(H, kappa=0.25, kappa1=0.25, margin=0):
    U, P, J = 2 * H + 2, 2 * H + 2, 6
    ext = make_nbrs(U, P, 0, J, depth_tax(kappa, kappa1), 0)
    base = make_nbrs(U, 0, 0, J, lambda a, b: 0, 0)
    pts = [(2, 0, round(fu * H), round(fv * H), round(fp * H), 0)
           for fu in (0, 0.25, 0.5, 1) for fv in (0, 0.25, 0.5, 1) for fp in (0.5, 1, 1.5)
           if fu or fv]
    base_of = lambda y: quad_of(y[2], y[3]) if y[0] == 2 else y
    return analyse(f"H={H}, confinement margin {margin}", ext, base, base_of, J, pts, margin)


def run_two_coordinates(H, kappa=0.25, kappa2=0.15):
    U, P, J = 2 * H + 2, 2 * H + 2, 6
    flat = lambda a, b: round(BASE * kappa)
    x2 = make_nbrs(U, P, P, J, flat, round(BASE * kappa2))
    x1 = make_nbrs(U, P, 0, J, flat, 0)
    x0 = make_nbrs(U, 0, 0, J, lambda a, b: 0, 0)
    fr = (0, 0.5, 1)
    pts2 = [(2, 0, round(fu * H), round(fv * H), round(fp * H), round(fp2 * H))
            for fu in fr for fv in fr for fp in (0, 0.5, 1.5) for fp2 in (0.5, 1.5) if fu or fv]
    pts1 = [(2, 0, x[2], x[3], x[4], 0) for x in pts2 if x[4] > 0]
    pts1 = sorted(set(pts1))
    forget2 = lambda y: (quad_of(y[2], y[3]) if y[4] == 0 else (2, 0, y[2], y[3], y[4], 0)) if y[0] == 2 else y
    forget1 = lambda y: quad_of(y[2], y[3]) if y[0] == 2 else y
    r1 = analyse(f"H={H} layer 1 (first coordinate over the base)", x1, x0, forget1, J, pts1)
    r2 = analyse(f"H={H} layer 2 (second coordinate over layer 1)", x2, x1, forget2, J, pts2)
    return r1, r2


if __name__ == "__main__":
    log("Item 2: depth-dependent tax (kappa = 0.25, extra 0.25 * 2^(-depth/2) per boundary curve)")
    for H in (8, 16):
        for margin in (0, 1, 2):
            run_depth_dependent(H, margin=margin)
    log("Item 6: two taxed coordinates (kappa = 0.25 and 0.15)")
    for H in (6, 10):
        run_two_coordinates(H)
    log("done")
