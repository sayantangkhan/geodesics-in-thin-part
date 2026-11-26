import ThinPart.Contraction

/-!
# Taxed, confined coordinates preserve ball contraction

This is the "metric half" of the sup-metric model.

`X₀` is the *base*: the model of the part of the space where no taxed progress has been
made (in the simulation, the chain of sup-metric quadrants).  `X` is the *extension*:
points of `X` also carry progress in a direction that is taxed, i.e. more expensive in
the metric of `X` than it would be if the one-sided curve were allowed to get short.

The main theorem `TaxedExtension.ballRobust` says: if balls that (almost) miss the axis
have bounded projection in the base, the same holds in the extension, for the projection
`π₀ ∘ b`.  The statement carries a slack parameter `S` so that it can be iterated:
`TaxedExtension.ballRobust_tower` treats an extension of an extension, which is the
nested case of several taxed coordinates.

The structural hypotheses, all allowed an additive error `K`:

* `base_lipschitz`: forgetting the taxed coordinate does not increase distances;
* `untaxed_height`: for a point with no taxed progress, the distance to the axis is the
  distance in the base;
* `tax`: to leave the confinement region of a taxed point `x` one must pay at least the
  tax that `x` pays to reach the axis.  Precisely, for `y` outside the confinement region
  of `x`, either `y` is no closer to `x` than the axis is (by a margin `S`), or the excess
  of `d(x, axis)` over its base value is at most the excess of `d(x, y)` over its base
  value.

The remaining input is a hypothesis of the theorems: inside one confinement region the
projection varies by at most `D`.  In the application this is where
`ThinPart.SubsurfaceProjection.no_staircase_curve_short` is used.
-/

namespace ThinPart

open Metric

/-- Balls of radius `h x + S` around `x` have `π`-image of diameter at most `C`.
Here `h` plays the role of the distance to the axis. -/
def BallRobust {X T : Type*} [PseudoMetricSpace X] [PseudoMetricSpace T]
    (h : X → ℝ) (π : X → T) (S C : ℝ) : Prop :=
  ∀ x y, dist x y < h x + S → dist (π x) (π y) ≤ C

/-- A base space `X₀` together with an extension `X` by a taxed, confined coordinate. -/
structure TaxedExtension (X₀ X : Type*) [PseudoMetricSpace X₀] [PseudoMetricSpace X] where
  /-- Forget the taxed coordinate. -/
  b : X → X₀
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
  /-- Slack in the radius of the balls considered in the extension. -/
  S : ℝ
  base_lipschitz : ∀ x y : X, dist (b x) (b y) ≤ dist x y + K
  untaxed_height : ∀ x : X, ¬ taxed x → hX x ≤ h₀ (b x) + K
  tax : ∀ x y : X, taxed x → ¬ conf x y →
    hX x + S ≤ dist x y ∨ hX x - h₀ (b x) ≤ dist x y - dist (b x) (b y) + 2 * K

variable {X₀ X₁ X₂ X T : Type*} [PseudoMetricSpace X₀] [PseudoMetricSpace X₁]
  [PseudoMetricSpace X₂] [PseudoMetricSpace X] [PseudoMetricSpace T]

/-- **Ball contraction passes to a taxed extension.** -/
theorem TaxedExtension.ballRobust (E : TaxedExtension X₀ X) {π₀ : X₀ → T} {C D : ℝ}
    (hbase : BallRobust E.h₀ π₀ (E.S + 2 * E.K) C)
    (hconf : ∀ x y : X, E.conf x y → dist (π₀ (E.b x)) (π₀ (E.b y)) ≤ D) :
    BallRobust E.hX (π₀ ∘ E.b) E.S (max C D) := by
  intro x y hxy
  by_cases hx : E.taxed x
  · by_cases hc : E.conf x y
    · exact (hconf x y hc).trans (le_max_right _ _)
    · rcases E.tax x y hx hc with h | h
      · exact absurd hxy (not_lt.mpr h)
      · exact (hbase _ _ (by linarith)).trans (le_max_left _ _)
  · have h1 := E.base_lipschitz x y
    have h2 := E.untaxed_height x hx
    exact (hbase _ _ (by linarith)).trans (le_max_left _ _)

/-- **Nested taxed coordinates.**  An extension `X₂` of an extension `X₁` of `X₀`.  The
height of the middle space is shared, and the slack of the first extension pays for the
additive error of the second. -/
theorem TaxedExtension.ballRobust_tower (E₁ : TaxedExtension X₀ X₁)
    (E₂ : TaxedExtension X₁ X₂) {π₀ : X₀ → T} {C D₁ D₂ : ℝ}
    (hheight : E₂.h₀ = E₁.hX) (hslack : E₁.S = E₂.S + 2 * E₂.K)
    (hbase : BallRobust E₁.h₀ π₀ (E₁.S + 2 * E₁.K) C)
    (hconf₁ : ∀ x y : X₁, E₁.conf x y → dist (π₀ (E₁.b x)) (π₀ (E₁.b y)) ≤ D₁)
    (hconf₂ : ∀ x y : X₂, E₂.conf x y →
      dist (π₀ (E₁.b (E₂.b x))) (π₀ (E₁.b (E₂.b y))) ≤ D₂) :
    BallRobust E₂.hX (π₀ ∘ E₁.b ∘ E₂.b) E₂.S (max (max C D₁) D₂) := by
  have h₁ : BallRobust E₂.h₀ (π₀ ∘ E₁.b) (E₂.S + 2 * E₂.K) (max C D₁) := by
    rw [hheight, ← hslack]
    exact E₁.ballRobust hbase hconf₁
  exact E₂.ballRobust h₁ hconf₂

/-- **Strong contraction from robust ball contraction.**  When the axis `A` sits in `X`,
the height is the distance to `A`, and `π` is a coarse Lipschitz retraction onto `A`,
almost closest points on `A` of a ball missing `A` are uniformly close. -/
theorem BallRobust.strongly_contracting {A : Set X} {π : X → X} {h : X → ℝ}
    {S C L L₀ I ε : ℝ} (hball : BallRobust h π S C) (hgeo : HasGeodesics X)
    (hheight : ∀ x, h x = infDist x A) (hS : 0 ≤ S) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hlip : ∀ x y, dist (π x) (π y) ≤ L * dist x y + L₀)
    (haxis : ∀ a ∈ A, dist (π a) a ≤ I)
    {x y a b : X} (hxy : dist x y < infDist x A)
    (ha : a ∈ A) (hax : dist x a ≤ infDist x A + ε)
    (hb : b ∈ A) (hby : dist y b ≤ infDist y A + ε) :
    dist a b ≤ 3 * C + 2 * (L * (ε + 1) + L₀ + I) := by
  have hBC : BallContracting A π C L L₀ I :=
    { C_nonneg := hC
      L_nonneg := hL
      ball := fun x y hd => hball x y (by rw [hheight]; linarith)
      lipschitz := hlip
      onAxis := haxis }
  exact hBC.strongly_contracting hgeo hxy ha hax hb hby

end ThinPart
