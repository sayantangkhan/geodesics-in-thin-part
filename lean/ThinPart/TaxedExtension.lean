import ThinPart.Contraction

/-!
# Taxed, confined coordinates preserve ball contraction

This is the "metric half" of the sup-metric model.

`X₀` is the *base*: the model of the part of the space where no taxed progress has been
made (in the simulation, the chain of sup-metric quadrants).  `X` is the *extension*:
points of `X` also carry progress in a direction that is taxed, i.e. more expensive in
the metric of `X` than it would be if the one-sided curve were allowed to get short.

The theorem says: if balls missing the axis have bounded projection in the base, then
the same holds in the extension, for the projection `π₀ ∘ b`.

The structural hypotheses, all allowed an additive error:

* `base_lipschitz`: forgetting the taxed coordinate does not increase distances;
* `untaxed_height`: for a point with no taxed progress, the distance to the axis is the
  distance in the base;
* `tax`: to leave the confinement region of a taxed point `x` one must pay at least the
  tax that `x` pays to reach the axis.  Precisely, for `y` outside the confinement region
  of `x`, either `y` is no closer to `x` than the axis is, or the excess of `d(x, axis)`
  over its base value is at most the excess of `d(x, y)` over its base value;
* `confined`: within one confinement region the projection varies by at most `D`.

`confined` is where `ThinPart.SubsurfaceProjection.no_staircase_curve_short` is used in
the application: a point with a lot of taxed progress cannot have a staircase curve
crossing the support short, so it stays over one product region.
-/

namespace ThinPart

open Metric

/-- A base space `X₀` together with an extension `X` by taxed, confined coordinates. -/
structure TaxedExtension (X₀ X T : Type*) [PseudoMetricSpace X₀] [PseudoMetricSpace X]
    [PseudoMetricSpace T] where
  /-- Forget the taxed coordinate. -/
  b : X → X₀
  /-- The projection in the base. -/
  π₀ : X₀ → T
  /-- Distance to the axis in the base. -/
  h₀ : X₀ → ℝ
  /-- Distance to the axis in the extension. -/
  hX : X → ℝ
  /-- `taxed x`: the point `x` has made taxed progress. -/
  taxed : X → Prop
  /-- `conf x y`: `y` lies in the confinement region of `x`. -/
  conf : X → X → Prop
  /-- Additive error allowed in the structural hypotheses. -/
  K : ℝ
  /-- Contraction constant of the base. -/
  C : ℝ
  /-- Variation of the projection inside a confinement region. -/
  D : ℝ
  /-- Robust ball contraction in the base. -/
  base_ball : ∀ x y : X₀, dist x y < h₀ x + 2 * K → dist (π₀ x) (π₀ y) ≤ C
  base_lipschitz : ∀ x y : X, dist (b x) (b y) ≤ dist x y + K
  untaxed_height : ∀ x : X, ¬ taxed x → hX x ≤ h₀ (b x) + K
  tax : ∀ x y : X, taxed x → ¬ conf x y →
    hX x ≤ dist x y ∨ hX x - h₀ (b x) ≤ dist x y - dist (b x) (b y) + 2 * K
  confined : ∀ x y : X, conf x y → dist (π₀ (b x)) (π₀ (b y)) ≤ D

variable {X₀ X T : Type*} [PseudoMetricSpace X₀] [PseudoMetricSpace X]
  [PseudoMetricSpace T]

/-- **Ball contraction passes to the taxed extension.**  If `y` is closer to `x` than the
axis is, then the projections of `x` and `y` are within `max C D`. -/
theorem TaxedExtension.ball (E : TaxedExtension X₀ X T) {x y : X}
    (hxy : dist x y < E.hX x) :
    dist (E.π₀ (E.b x)) (E.π₀ (E.b y)) ≤ max E.C E.D := by
  by_cases hx : E.taxed x
  · by_cases hc : E.conf x y
    · exact (E.confined x y hc).trans (le_max_right _ _)
    · rcases E.tax x y hx hc with h | h
      · exact absurd hxy (not_lt.mpr h)
      · exact (E.base_ball _ _ (by linarith)).trans (le_max_left _ _)
  · have h1 := E.base_lipschitz x y
    have h2 := E.untaxed_height x hx
    exact (E.base_ball _ _ (by linarith)).trans (le_max_left _ _)

/-- **Strong contraction of the axis in the taxed extension.**  Combine `ball` with the
criterion of `ThinPart.Contraction`: when the axis `A` sits in `X`, the height `hX` is
the distance to `A`, and the projection `π₀ ∘ b` is a coarse Lipschitz retraction onto
`A`, almost closest points on `A` of a ball missing `A` are uniformly close. -/
theorem TaxedExtension.strongly_contracting (E : TaxedExtension X₀ X X) {A : Set X}
    {L L₀ I ε : ℝ} (hgeo : HasGeodesics X) (hheight : ∀ x, E.hX x = infDist x A)
    (hL : 0 ≤ L) (hC : 0 ≤ E.C)
    (hlip : ∀ x y, dist (E.π₀ (E.b x)) (E.π₀ (E.b y)) ≤ L * dist x y + L₀)
    (haxis : ∀ a ∈ A, dist (E.π₀ (E.b a)) a ≤ I)
    {x y a b : X} (hxy : dist x y < infDist x A)
    (ha : a ∈ A) (hax : dist x a ≤ infDist x A + ε)
    (hb : b ∈ A) (hby : dist y b ≤ infDist y A + ε) :
    dist a b ≤ 3 * max E.C E.D + 2 * (L * (ε + 1) + L₀ + I) := by
  have hBC : BallContracting A (fun x => E.π₀ (E.b x)) (max E.C E.D) L L₀ I :=
    { C_nonneg := hC.trans (le_max_left _ _)
      L_nonneg := hL
      ball := fun x y h => E.ball (by rw [hheight]; exact h)
      lipschitz := hlip
      onAxis := haxis }
  exact hBC.strongly_contracting hgeo hxy ha hax hb hby

end ThinPart
