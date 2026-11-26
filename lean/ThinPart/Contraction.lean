import Mathlib

/-!
# From a ball-contracting map to strong contraction

A set `A` in a metric space is *strongly contracting* if balls disjoint from `A` have
closest-point projections to `A` of uniformly bounded diameter.  Closest-point projection
is awkward to control directly.  This file proves a criterion in the style of
Masur–Minsky: it is enough to find *some* map `π` that

* is coarsely Lipschitz,
* moves points of `A` a bounded amount, and
* sends every ball disjoint from `A` to a set of bounded diameter.

Then every (almost) closest point of `x` on `A` is close to `π x`, so the actual
closest-point projection is strongly contracting.  The space is assumed geodesic in the
weak sense `HasGeodesics`.
-/

namespace ThinPart

open Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Any two points are joined by a geodesic: one can stop at any prescribed distance. -/
def HasGeodesics (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x a : X, ∀ s : ℝ, 0 ≤ s → s ≤ dist x a → ∃ z, dist x z = s ∧ dist z a = dist x a - s

/-- `π` is a ball-contracting coarse retraction onto `A`. -/
structure BallContracting (A : Set X) (π : X → X) (C L L₀ I : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  L_nonneg : 0 ≤ L
  /-- A ball that misses `A` has `π`-image of diameter at most `C`. -/
  ball : ∀ x y, dist x y < infDist x A → dist (π x) (π y) ≤ C
  /-- `π` is coarsely Lipschitz. -/
  lipschitz : ∀ x y, dist (π x) (π y) ≤ L * dist x y + L₀
  /-- `π` moves points of `A` by at most `I`. -/
  onAxis : ∀ a ∈ A, dist (π a) a ≤ I

variable {A : Set X} {π : X → X} {C L L₀ I : ℝ}

/-- Every `ε`-almost closest point of `x` on `A` is close to `π x`. -/
theorem BallContracting.dist_proj_le (h : BallContracting A π C L L₀ I)
    (hgeo : HasGeodesics X) {x a : X} {ε : ℝ} (ha : a ∈ A)
    (hε : dist x a ≤ infDist x A + ε) :
    dist (π x) a ≤ C + L * (ε + 1) + L₀ + I := by
  have hR : infDist x A ≤ dist x a := infDist_le_dist_of_mem ha
  have hI := h.onAxis a ha
  by_cases h1 : infDist x A ≤ 1
  · have hl := h.lipschitz x a
    have hmul : L * dist x a ≤ L * (ε + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) h.L_nonneg
    have tri := dist_triangle (π x) (π a) a
    linarith [h.C_nonneg]
  · rw [not_le] at h1
    obtain ⟨z, hz1, hz2⟩ := hgeo x a (infDist x A - 1) (by linarith) (by linarith)
    have hb := h.ball x z (by rw [hz1]; linarith)
    have hl := h.lipschitz z a
    have hmul : L * dist z a ≤ L * (ε + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hz2]; linarith) h.L_nonneg
    have t1 := dist_triangle (π x) (π z) a
    have t2 := dist_triangle (π z) (π a) a
    linarith

/-- **Strong contraction.**  If the ball `B(x, d(x, A))` contains `y`, then any
`ε`-almost closest points `a` of `x` and `b` of `y` on `A` are uniformly close. -/
theorem BallContracting.strongly_contracting (h : BallContracting A π C L L₀ I)
    (hgeo : HasGeodesics X) {x y a b : X} {ε : ℝ} (hxy : dist x y < infDist x A)
    (ha : a ∈ A) (hax : dist x a ≤ infDist x A + ε)
    (hb : b ∈ A) (hby : dist y b ≤ infDist y A + ε) :
    dist a b ≤ 3 * C + 2 * (L * (ε + 1) + L₀ + I) := by
  have h1 := h.dist_proj_le hgeo ha hax
  have h2 := h.dist_proj_le hgeo hb hby
  have h3 := h.ball x y hxy
  have tri := dist_triangle4 a (π x) (π y) b
  rw [dist_comm a (π x)] at tri
  linarith

end ThinPart
