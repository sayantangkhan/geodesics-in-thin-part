"""Is the tax the same for different mapping classes?

For several hyperbolic elements M of PSL(2, Z), acting as braids of the three points of
N_{1,3}, compare the Teichmuller translation length with the length of the lifted
Teichmuller geodesic in the slice of size c.  (For M = [[0,-1],[1,4]] optimising the path
changed this length by 1e-4, so the lift is a good estimate of the translation length.)
Run with `uv run python -m thin_part_sim.finsler_tax_classes`.
"""
import numpy as np

from .common import log
from .finsler_gate import shape
from .finsler_path import curve_length, geodesic, norm_sym

CLASSES = {
    "[[0,-1],[1,4]]  (trace 4)": (0, -1, 1, 4),
    "[[2,1],[1,1]]   (trace 3)": (2, 1, 1, 1),
    "[[1,2],[2,5]]   (trace 6)": (1, 2, 2, 5),
    "[[3,2],[1,1]]   (trace 4)": (3, 2, 1, 1),
    "[[5,2],[2,1]]   (trace 6)": (5, 2, 2, 1),
}


def axis(m, segments):
    a, b, c, d = m
    tr = a + d
    ell = 2 * np.arccosh(tr / 2)  # curvature -1 translation length
    disc = np.sqrt(tr * tr - 4)
    r1, r2 = ((a - d) + disc) / (2 * c), ((a - d) - disc) / (2 * c)
    centre, radius = (r1 + r2) / 2, abs(r1 - r2) / 2
    act = lambda t: (a * t + b) / (c * t + d)
    for sign in (1, -1):
        pts = centre + radius * (np.tanh(sign * np.linspace(-ell / 2, ell / 2, segments + 1))
                                 + 1j / np.cosh(np.linspace(-ell / 2, ell / 2, segments + 1)))
        if abs(act(pts[0]) - pts[-1]) < 1e-9:
            return pts, ell / 2
    raise RuntimeError("axis orientation")


if __name__ == "__main__":
    for c in (0.3, 0.15):
        log(f"slice size c = {c}")
        for name, m in CLASSES.items():
            segs = 12 * max(1, round(np.arccosh((m[0] + m[3]) / 2) / 0.65))
            pts, tau_t = axis(m, segs)
            length = sum(curve_length(lambda t, k=k: c * shape(geodesic(pts[k], pts[k + 1], t)), norm_sym)
                         for k in range(segs))
            log(f"    {name}: Teichmuller {tau_t:.5f}, in the slice {length:.5f}, tax {100 * (length / tau_t - 1):.2f}%")
