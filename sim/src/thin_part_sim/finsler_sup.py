"""Item 1: is the Teichmuller norm a sup norm in (base motion, motion of beta)?

Same symmetric configuration of N_{1,4} as in finsler_tax.py.  Two tangent vectors:
  v_base: the pair moves rigidly (a base direction),
  v_beta: the pair separation changes, d(log separation)/dt = e^{i chi}
          (chi = 0 changes the length of beta, chi = pi/2 twists it).
Scale v_beta so that F(t v_beta) = F(v_base) and report

    R = F(v_base + t v_beta) / F(v_base).

R = 1 for a sup norm, sqrt(2) for a Euclidean norm, 2 for an l^1 norm.
Run with `uv run python -m thin_part_sim.finsler_sup`.
"""
import csv
from pathlib import Path

import numpy as np

from .common import log
from .finsler import symmetric_config

OUT = Path(__file__).resolve().parents[2] / "out"


def main():
    OUT.mkdir(exist_ok=True)
    a, theta = 0.3, 0.0
    rows = []
    for phi in (0.0, np.pi / 2):
        for chi in (0.0, np.pi / 2, np.pi / 4):
            log(f"base direction {phi:.2f}, beta direction {chi:.2f}")
            for k in range(1, 11):
                s = a * 10 ** (-k / 2)
                d = 0.5 * s * np.exp(1j * theta)
                z = [a, -a, -d, d]
                c = np.exp(1j * phi)
                cfg, vb = symmetric_config(z, [0, 0, c, c])
                lam = np.exp(1j * chi)
                _, vbeta = symmetric_config(z, [0, 0, -d * lam, d * lam])
                fb, fbeta = cfg.norm(vb), cfg.norm(vbeta)
                t = fb / fbeta
                r = cfg.norm(vb + t * vbeta) / fb
                rows.append({"phi": phi, "chi": chi, "s_over_a": s / a, "F_base": fb, "F_beta": fbeta, "R": r})
                log(f"    s/a=1e-{k / 2:<4} F_base={fb:.5f} F_beta={fbeta:.5f}  R={r:.5f}")
    with (OUT / "finsler_sup.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    log("done")


if __name__ == "__main__":
    main()
