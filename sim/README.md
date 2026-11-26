# thin-part-sim

Tier-1 simulation of the sup-metric model of product regions.

- `uv run thin-part-sim` runs both experiments (`--quick` for a short version); results go to `out/`.
- `uv run python -m thin_part_sim.check_axioms` checks the hypotheses of the Lean structure `TaxedExtension` on the model.

- `uv run python -m thin_part_sim.finsler_check` validates the Teichmüller norm code; `uv run python -m thin_part_sim.finsler_tax` measures how the cost of base motion on N_{1,4} depends on the depth of a two-sided curve.
