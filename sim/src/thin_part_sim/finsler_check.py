"""Validation of finsler.py.  Run with `uv run python -m thin_part_sim.finsler_check`."""
import numpy as np
from scipy.special import gamma

from .common import log
from .finsler import Config, symmetric_config


def four_point(a, refine=1):
    """Norm of d/da on the Teichmuller space of the sphere minus {0, 1, a, infinity}."""
    c = 2 + 1.5j
    pts = np.array([-1 / c, 1 / (1 - c), 1 / (a - c), 0.0])
    vel = np.array([0, 0, -1 / (a - c) ** 2, 0])
    return Config(pts, refine).norm(vel)


if __name__ == "__main__":
    # Teichmuller (= curvature -4 hyperbolic) density of C - {0, 1} at -1: Hempel's value
    exact = 4 * np.pi**2 / gamma(0.25) ** 4
    for refine in (1, 2):
        got = four_point(-1.0, refine)
        log(f"4 punctures, a = -1, refine={refine}: computed {got:.8f}, exact {exact:.8f}, rel. error {got / exact - 1:+.2e}")

    # Mobius covariance: z -> 1 - z and z -> 1/z give density(2) = density(-1), density(1/2) = 4 density(-1)
    for a, factor in ((2.0, 1.0), (0.5, 4.0)):
        got = four_point(a)
        log(f"4 punctures, a = {a}: computed {got:.8f}, expected {factor * exact:.8f}, rel. error {got / (factor * exact) - 1:+.2e}")

    z = np.array([0.3, -0.3, 0.05 + 0.02j])
    v = np.array([0.0, 0.0, 1.0])
    vals = []
    for alpha in (0.7, 1.1, 0.3):
        for refine in (1, 2):
            cfg, wd = symmetric_config(z, v, alpha, refine)
            vals.append(cfg.norm(wd))
            log(f"RP^2 minus 3 points, rotation alpha={alpha}, refine={refine}: norm {vals[-1]:.8f}")
    log(f"spread over rotations and refinements: {max(vals) / min(vals) - 1:.2e}")
