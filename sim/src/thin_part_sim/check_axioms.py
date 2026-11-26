"""Check, on the simulated model, the hypotheses of the Lean structure `TaxedExtension`.

For each taxed sample point x (in the slab over Q_0) and every vertex y we compare
distances in the extension (d_Y) with distances in the base (the quadrant complex with
no slabs).  We report the smallest additive error K for which the Lean hypotheses
`base_lipschitz` and `tax` hold, and the projection spread D inside a confinement region.
Run with `uv run python -m thin_part_sim.check_axioms`.
"""
import heapq
import math

from . import s2
from .common import height, log, proj


def dijkstra(nbrs, x):
    dist = {x: 0}
    heap = [(0, x)]
    while heap:
        d, y = heapq.heappop(heap)
        if d > dist[y]:
            continue
        for w, c in nbrs(y):
            if d + c < dist.get(w, math.inf):
                dist[w] = d + c
                heapq.heappush(heap, (d + c, w))
    return dist


def base_of(x):
    if x[0] != 2:
        return x
    _, k, u, v, _ = x
    return (1, k + 1, v, 0, 0) if u == 0 else (1, k, u, v, 0)


def in_conf(y):  # confinement region of a point of the slab over Q_0
    if y[0] == 2:
        return y[1] == 0
    return y[0] == 1 and (y[1] == 0 or (y[1] == 1 and y[3] == 0))


def base_height(x):
    return 0 if x[0] == 0 else height(x[2], x[3]) * s2.BASE


def check(H: int, kappa: float) -> None:
    U, P, J = 2 * H + 2, 2 * H + 2, 6
    tax = round(s2.BASE * (1 + kappa))
    ext = s2.make_nbrs(U, P, J, tax)
    hX, _, _ = s2.to_axis(ext, J)
    slabs = s2.SLABS
    base = s2.make_nbrs(U, P, J, tax)  # lifts() reads SLABS at call time; cleared below
    pts = [x for x in s2.sample_points(H) if x[0] == 2]
    k_lip = k_tax = -math.inf
    spread = 0
    for i, x in enumerate(pts, 1):
        s2.SLABS = slabs
        dY = dijkstra(ext, x)
        s2.SLABS = ()
        bx = base_of(x)
        d0 = dijkstra(base, bx)
        h0 = base_height(bx)
        lo_x, hi_x = proj(bx[1], bx[2], bx[3])
        for y, d in dY.items():
            by = base_of(y)
            k_lip = max(k_lip, d0[by] - d)
            if in_conf(y):
                if by[0] == 1:
                    lo_y, hi_y = proj(by[1], by[2], by[3])
                    spread = max(spread, hi_y - lo_x, hi_x - lo_y)
            elif hX[x] > d:  # first alternative of `tax` fails; need the second
                k_tax = max(k_tax, (hX[x] - h0) - (d - d0[by]))
        if i % 15 == 0 or i == len(pts):
            log(f"    H={H}: {i:2d}/{len(pts)} points; base_lipschitz error {k_lip / s2.BASE:+.2f}, "
                f"tax error {k_tax / s2.BASE:+.2f}, spread in confinement region {spread}")
    s2.SLABS = slabs
    log(f"  H={H}: hypotheses hold with K >= {max(k_lip, k_tax / 2, 0) / s2.BASE:.2f} and D = {spread}")


if __name__ == "__main__":
    log("Checking the Lean hypotheses (TaxedExtension) on the simulated model, kappa=0.25")
    for H in (8, 12, 16):
        check(H, 0.25)
