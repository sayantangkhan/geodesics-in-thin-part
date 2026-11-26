"""Shared pieces of the sup-metric ("staircase") model.

Model.  The axis A is the integer line.  Two-sided curves gamma_j (j in Z) have
gates at axis position j; gamma_j and gamma_k are disjoint iff |j-k| <= 1.
Q_j is the quadrant {(u, v) : u, v >= 0} of depths of (gamma_j, gamma_{j+1})
with the sup metric (king moves, cost 1).  The ray v = 0 of Q_j is glued to the
ray u = 0 of Q_{j-1}: both are "gamma_j alone is short", written R(j, u).
R(j, 1) is joined to the axis point j.  The corner of a quadrant is not a vertex.

A quadrant vertex is a triple (j, u, v) with u >= 1, v >= 0.
"""
import time

T0 = time.time()


def log(msg: str) -> None:
    print(f"[{time.time() - T0:7.1f}s] {msg}", flush=True)


def height(u: int, v: int) -> int:
    """Sup-metric distance from (j, u, v) to the axis."""
    return max(u, v) + (1 if u == v else 0)


def proj(j: int, u: int, v: int) -> tuple[int, int]:
    """Interval of nearest axis points of (j, u, v)."""
    if u > v:
        return (j, j)
    if v > u:
        return (j + 1, j + 1)
    return (j, j + 1)


def quad_nbrs(j: int, u: int, v: int, U: int) -> list[tuple[int, int, int]]:
    """Neighbours of a quadrant vertex inside the quadrant complex (cost 1 each)."""
    out = []
    if v >= 1:  # interior of Q_j
        for du in (-1, 0, 1):
            for dv in (-1, 0, 1):
                if du == 0 and dv == 0:
                    continue
                a, b = u + du, v + dv
                if a > U or b > U or (a == 0 and b == 0):
                    continue
                out.append((j + 1, b, 0) if a == 0 else (j, a, b))
    else:  # the ray R(j, u): lies in Q_j as (u, 0) and in Q_{j-1} as (0, u)
        for du in (-1, 0, 1):
            for dv in (0, 1):
                if du == 0 and dv == 0:
                    continue
                a = u + du
                if a > U or (a == 0 and dv == 0):
                    continue
                out.append((j + 1, 1, 0) if a == 0 else (j, a, dv))
        for db in (-1, 0, 1):
            b = u + db
            if b <= U:
                out.append((j - 1, 1, b))
    return out
