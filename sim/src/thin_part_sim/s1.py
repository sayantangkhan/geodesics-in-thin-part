"""Experiment S1: how far can the d_T-projection drift along paths with slack?

Start at x = R(0, rho) (height rho, projection 0).  A path of length s from x is
admissible if every point z on it satisfies

    height(z) >= (R - s) / (1 + eta),   R = (1 + eta) * rho,   s < R.

This is exactly what weak convexity (d_eps <= (1+eta) d_T) lets us say about a
d_eps-geodesic inside the d_eps-ball of radius d_eps(x, A) when the distance from
x to A is maximally distorted.  It is NOT a metric; it is "what the axioms allow".

We compute the set of admissible endpoints by a time-dependent Dijkstra (waiting
is allowed, since the constraint relaxes with time) and report the largest drift
of the projection, measured conservatively.
"""
import heapq
import math

from .common import height, log, proj, quad_nbrs


def predicted_switches(rho: int, eta: float) -> float:
    return math.log(rho) / math.log((1 + eta) / eta)


def run(rho: int, eta: float) -> dict:
    R = (1 + eta) * rho
    J = int(predicted_switches(rho, eta)) + 5
    start = (0, rho, 0)
    arr = {start: 0.0}
    heap = [(0.0, start)]
    drift = 0
    drift_height = rho
    pops = 0
    while heap:
        s, x = heapq.heappop(heap)
        if s > arr[x]:
            continue
        pops += 1
        if pops % 500_000 == 0:
            log(f"      ... {pops:,} vertices settled, drift so far {drift}")
        j, u, v = x
        tmin, _ = proj(j, u, v)
        if tmin > drift:
            drift, drift_height = tmin, height(u, v)
        for w in quad_nbrs(j, u, v, rho):
            if not (-2 <= w[0] <= J):  # the model is symmetric; follow j >= 0
                continue
            h = height(w[1], w[2])
            cand = max(s + 1.0, (1 + eta) * (rho - h))
            if cand >= R - 1e-9:
                continue
            if cand < arr.get(w, math.inf):
                arr[w] = cand
                heapq.heappush(heap, (cand, w))
    return {
        "rho": rho,
        "eta": eta,
        "drift": drift,
        "drift_height": drift_height,
        "predicted": predicted_switches(rho, eta),
        "settled": pops,
    }
