# thin-part-sim

Tier-1 simulation of the sup-metric model of product regions.

- `uv run thin-part-sim` runs both experiments (`--quick` for a short version); results go to `out/`.
- `uv run python -m thin_part_sim.check_axioms` checks the hypotheses of the Lean structure `TaxedExtension` on the model.

- `uv run python -m thin_part_sim.finsler_check` validates the Teichmüller norm code; `uv run python -m thin_part_sim.finsler_tax` measures how the cost of base motion on N_{1,4} depends on the depth of a two-sided curve.
- `uv run python -m thin_part_sim.finsler_sup`: is the norm a sup norm in (base motion, motion of a two-sided curve)?
- `uv run python -m thin_part_sim.s3`: the model with a depth-dependent tax, and with two taxed coordinates.
- `uv run python -m thin_part_sim.finsler_path slice <c>`: translation length of a reducible braid on the slice of size `c` of N_{1,3}; `pairfree <c>` repeats it on N_{1,4} with the internal motion of the puncture pair free.
- `uv run python -m thin_part_sim.finsler_gate <out|side|both> <n>`: numerical test of Conjecture G on N_{1,3} (shortest paths from psi^n w to a zero-progress point; run n = 0, 1, 2 in order, since each warm-starts from the previous).
- `uv run python -m thin_part_sim.s4` (add `--diag`) and `uv run python -m thin_part_sim.s5`: perturbed metrics on the quadrant complex; s5 has the corridor counterexample and the pinching-monotone controls.
