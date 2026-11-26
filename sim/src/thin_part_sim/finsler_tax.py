"""How does the cost of base motion depend on the depth of a two-sided curve?

Surface: N_{1,4} = RP^2 minus four points.  Three "points" p1, p2, q sit in a small disc
whose boundary is the one-sided curve delta; q is really a pair of punctures p3, p4 at
separation s, and beta is the two-sided curve around the pair.  psi is a braid of
p1, p2, q.  As s -> 0 the curve beta is pinched and the surface becomes N_{1,3}.

Configuration (Z/2-symmetric, on the axis of psi): p1 = a, p2 = -a, pair at +-(s/2) e^{i theta}.
Tangent vector: the pair moves rigidly with velocity e^{i phi} (a base direction).  By the
Z/2 symmetry this vector is tangent to the level set of the length of delta, and neither
internal motion of the pair nor rescaling of the cluster can reduce its norm.

We report  eta(s) = F_{N_{1,4}}(v) / F_{N_{1,3}}(v) - 1,  the relative extra cost of the
same base motion when beta has finite depth.  Run with
`uv run python -m thin_part_sim.finsler_tax`.
"""
import csv
from pathlib import Path

import numpy as np

from .common import log
from .finsler import symmetric_config

OUT = Path(__file__).resolve().parents[2] / "out"


def norm3(a, phi):
    cfg, wd = symmetric_config([a, -a, 0.0], [0, 0, np.exp(1j * phi)])
    return cfg.norm(wd)


def norm4(a, s, theta, phi, quotient=False):
    d = 0.5 * s * np.exp(1j * theta)
    z = [a, -a, -d, d]
    c = np.exp(1j * phi)
    cfg, wd = symmetric_config(z, [0, 0, c, c])
    if not quotient:
        return cfg.norm(wd)
    # quotient norm: allow free internal motion of the pair and free rescaling of the cluster
    extra = [symmetric_config(z, e)[1] for e in ([0, 0, -0.5, 0.5], [0, 0, -0.5j, 0.5j], z)]
    return cfg.norm(wd, extra)


def main():
    OUT.mkdir(exist_ok=True)
    rows = []
    cases = [(a, theta, phi) for a in (0.3, 0.15) for theta in (0.0, np.pi / 2) for phi in (0.0, np.pi / 2, np.pi / 4)]
    ks = list(range(1, 17))
    log(f"{len(cases)} cases x {len(ks)} separations")
    for ci, (a, theta, phi) in enumerate(cases, 1):
        f0 = norm3(a, phi)
        log(f"[case {ci}/{len(cases)}] cluster radius a={a}, pair angle={theta:.2f}, direction={phi:.2f}: "
            f"pinched norm F0={f0:.6f}")
        for k in ks:
            s = a * 10 ** (-k / 2)
            f = norm4(a, s, theta, phi)
            row = {"a": a, "theta": theta, "phi": phi, "s": s, "L": np.log(a / s), "F": f, "F0": f0,
                   "eta": f / f0 - 1}
            if k in (2, 8):
                row["eta_quotient"] = norm4(a, s, theta, phi, quotient=True) / f0 - 1
            rows.append(row)
            extra = f"  (with free pair motion and rescaling: {row['eta_quotient']:+.3e})" if "eta_quotient" in row else ""
            log(f"    s/a=1e-{k / 2:<4} log(a/s)={row['L']:5.2f}  eta={row['eta']:+.4e}{extra}")
        sel = [r for r in rows if (r["a"], r["theta"], r["phi"]) == (a, theta, phi) and r["L"] > 6]
        slope = np.polyfit(np.log([r["L"] for r in sel]), np.log([abs(r["eta"]) for r in sel]), 1)[0]
        log(f"    fit for log(a/s) > 6:  |eta| ~ log(a/s)^({slope:.2f})")
    with (OUT / "finsler_tax.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["a", "theta", "phi", "s", "L", "F", "F0", "eta", "eta_quotient"])
        w.writeheader()
        w.writerows(rows)
    log("done")


if __name__ == "__main__":
    main()
