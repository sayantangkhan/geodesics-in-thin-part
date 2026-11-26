"""Tier-1 simulation of the sup-metric model.  Run with `uv run thin-part-sim`."""
import csv
import sys
from pathlib import Path

from . import s1, s2
from .common import log

OUT = Path(__file__).resolve().parents[2] / "out"


def main() -> None:
    quick = "--quick" in sys.argv
    OUT.mkdir(exist_ok=True)

    rhos = [8, 16, 32, 64, 128] if quick else [8, 16, 32, 64, 128, 256, 512]
    etas = [0.02, 0.1, 0.25, 0.5, 1.0]
    jobs = [(eta, rho) for eta in etas for rho in rhos]
    log(f"S1: projection drift along paths with slack ({len(jobs)} runs)")
    s1_rows = []
    for i, (eta, rho) in enumerate(jobs, 1):
        r = s1.run(rho, eta)
        s1_rows.append(r)
        log(
            f"  [{i:2d}/{len(jobs)}] eta={eta:<4} rho={rho:4d}: drift={r['drift']:2d} "
            f"(reached at height {r['drift_height']}; model predicts ~{r['predicted']:.1f}) "
            f"[{r['settled']:,} vertices]"
        )
    write_csv(OUT / "s1.csv", s1_rows)

    kappa = 0.25
    heights = [8, 12] if quick else [8, 16, 24, 32]
    log(f"S2: ball-projection spread with taxed coordinates, kappa={kappa} ({len(heights)} sizes)")
    s2_rows = []
    for i, H in enumerate(heights, 1):
        log(f"  [{i}/{len(heights)}] height scale H={H}")
        s2_rows += s2.run(H, kappa)
    write_csv(OUT / "s2.csv", s2_rows)
    log("S2 summary (largest spread over all sampled balls):")
    for H in heights:
        for m in ("T", "Y"):
            sel = [r["spread"] for r in s2_rows if r["H"] == H and r["metric"] == m]
            log(f"    H={H:3d} d_{m}: max spread {max(sel)}, mean {sum(sel)/len(sel):.2f}")

    plot(s1_rows, etas)
    log(f"done; results in {OUT}")


def write_csv(path: Path, rows: list[dict]) -> None:
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def plot(rows: list[dict], etas: list[float]) -> None:
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, ax = plt.subplots(figsize=(7, 4.5))
    for eta in etas:
        sel = [r for r in rows if r["eta"] == eta]
        xs = [r["rho"] for r in sel]
        (line,) = ax.plot(xs, [r["drift"] for r in sel], "o-", label=f"slack $\\eta$ = {eta}")
        ax.plot(xs, [r["predicted"] for r in sel], ":", color=line.get_color(), alpha=0.6)
    ax.set_xscale("log", base=2)
    ax.set_xlabel("height $\\rho$ of the starting point")
    ax.set_ylabel("drift of the projection (axis units)")
    ax.set_title("S1: drift along admissible paths (dotted: $\\log\\rho/\\log((1+\\eta)/\\eta)$)")
    ax.legend(frameon=False)
    ax.grid(alpha=0.3)
    fig.tight_layout()
    fig.savefig(OUT / "s1_drift.png", dpi=150)
