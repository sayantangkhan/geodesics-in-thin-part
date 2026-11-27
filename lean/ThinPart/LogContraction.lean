import Mathlib

/-!
# Logarithmic contraction with a small constant

Setting: `dist` is the ambient metric (Teichmüller), `dS` the induced path
metric on a subset, `dA`/`dSA` the distances to the axis in the two metrics,
`π` a projection to the axis.

Hypotheses (all taken as given):
* `hcontr`: strong contraction in the ambient metric (ball form);
* `hle`:   `dist ≤ dS`;
* `hcmp`:  `dSA ≤ (1+κ) dA + t` (weak convexity, with threshold `t`);
* `hlip`:  `dSA` is 1-Lipschitz for `dS`;
* `σ` is a 1-Lipschitz path for `dS` (e.g. a `dS`-geodesic by arc length).

Conclusion: after `k` stages, i.e. up to time `(R-t)(1-qᵏ)` with
`q = κ/(1+κ)`, the projection has moved at most `k·C₀`.
-/

namespace ThinPart

variable {X : Type*} [PseudoMetricSpace X]

theorem stage_bound
    {dS : X → X → ℝ} {dA dSA : X → ℝ} {π : X → X} {C₀ κ t R L : ℝ}
    (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ) (htR : t ≤ R)
    (hcontr : ∀ x y, dist x y < dA x → dist (π x) (π y) ≤ C₀)
    (hle : ∀ x y, dist x y ≤ dS x y)
    (hcmp : ∀ z, dSA z ≤ (1 + κ) * dA z + t)
    (hlip : ∀ x z, dSA x ≤ dSA z + dS x z)
    (σ : ℝ → X)
    (hσ : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ L → dS (σ s) (σ s') ≤ s' - s)
    (hR : R < dSA (σ 0)) :
    ∀ k : ℕ, ∀ s, 0 ≤ s → s ≤ L → s ≤ (R - t) * (1 - (κ / (1 + κ)) ^ k) →
      dist (π (σ 0)) (π (σ s)) ≤ k * C₀ := by
  have h1κ : 0 < 1 + κ := by linarith
  set q : ℝ := κ / (1 + κ) with hq
  have hq0 : 0 ≤ q := div_nonneg hκ h1κ.le
  have hq1 : q ≤ 1 := by rw [hq, div_le_one h1κ]; linarith
  have hqκ : (1 + κ) * (1 - q) = 1 := by rw [hq]; field_simp; ring
  intro k
  induction k with
  | zero =>
    intro s hs0 _ hs
    have : s = 0 := by simp at hs; linarith
    subst this; simp
  | succ k ih =>
    intro s hs0 hsL hs
    set sk : ℝ := (R - t) * (1 - q ^ k) with hsk
    have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0 k
    have hqk1 : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    by_cases hcase : s ≤ sk
    · have := ih s hs0 hsL hcase
      push_cast; nlinarith
    · rw [not_le] at hcase
      have hsk0 : 0 ≤ sk := mul_nonneg (by linarith) (by linarith)
      have hskL : sk ≤ L := by linarith
      have h1 := ih sk hsk0 hskL le_rfl
      -- the centre of this stage is still far from the axis
      have h2 : dS (σ 0) (σ sk) ≤ sk - 0 := hσ 0 sk le_rfl hsk0 hskL
      have h3 := hlip (σ 0) (σ sk)
      have h4 := hcmp (σ sk)
      have h5 : dist (σ sk) (σ s) ≤ s - sk :=
        (hle _ _).trans (hσ sk s hsk0 hcase.le hsL)
      -- length of the stage
      have h6 : (1 + κ) * (s - sk) ≤ (R - t) * q ^ k := by
        have : s - sk ≤ (R - t) * q ^ k * (1 - q) := by
          have : (R - t) * (1 - q ^ (k + 1)) - sk = (R - t) * q ^ k * (1 - q) := by
            rw [hsk, pow_succ]; ring
          linarith
        calc (1 + κ) * (s - sk) ≤ (1 + κ) * ((R - t) * q ^ k * (1 - q)) :=
              mul_le_mul_of_nonneg_left this h1κ.le
          _ = (R - t) * q ^ k * ((1 + κ) * (1 - q)) := by ring
          _ = (R - t) * q ^ k := by rw [hqκ, mul_one]
      have h7 : (R - t) * q ^ k < (1 + κ) * dA (σ sk) := by
        have : R - sk = t + (R - t) * q ^ k := by rw [hsk]; ring
        linarith
      have h8 : dist (σ sk) (σ s) < dA (σ sk) := by
        have : (1 + κ) * dist (σ sk) (σ s) < (1 + κ) * dA (σ sk) := by nlinarith
        exact lt_of_mul_lt_mul_left this h1κ.le
      have h9 := hcontr _ _ h8
      have := dist_triangle (π (σ 0)) (π (σ sk)) (π (σ s))
      push_cast; linarith

/-- Number of stages: about `log (R - t) / log (1 + 1/κ)`. -/
theorem exists_stage_count {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) :
    ∃ k : ℕ, (k : ℝ) ≤ Real.log ρ / Real.log (1 + 1 / κ) + 1 ∧
      ρ * (κ / (1 + κ)) ^ k ≤ 1 := by
  have h1κ : 0 < 1 + κ := by linarith
  have hb : 1 < 1 + 1 / κ := by have := one_div_pos.mpr hκ; linarith
  have hlb : 0 < Real.log (1 + 1 / κ) := Real.log_pos hb
  have hρ0 : 0 < ρ := by linarith
  refine ⟨⌈Real.log ρ / Real.log (1 + 1 / κ)⌉₊, ?_, ?_⟩
  · have h0 : 0 ≤ Real.log ρ / Real.log (1 + 1 / κ) :=
      div_nonneg (Real.log_nonneg hρ) hlb.le
    exact (Nat.ceil_lt_add_one h0).le
  · set k := ⌈Real.log ρ / Real.log (1 + 1 / κ)⌉₊
    have hk : Real.log ρ / Real.log (1 + 1 / κ) ≤ k := Nat.le_ceil _
    have hinv : κ / (1 + κ) = (1 + 1 / κ)⁻¹ := by field_simp; ring
    rw [hinv, inv_pow]
    have hpow : ρ ≤ (1 + 1 / κ) ^ k := by
      have : Real.log ρ ≤ k * Real.log (1 + 1 / κ) := by
        rwa [div_le_iff₀ hlb] at hk
      have h2 : Real.log ρ ≤ Real.log ((1 + 1 / κ) ^ k) := by
        rwa [Real.log_pow]
      exact (Real.log_le_log_iff hρ0 (by positivity)).mp h2
    have hpos : 0 < (1 + 1 / κ) ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_one hpos]; exact hpow

/-- **Logarithmic contraction.** Every point of the path up to time `R - t - 1`
projects within `(log (R-t) / log (1 + 1/κ) + 1) · C₀` of the projection of
the starting point. -/
theorem log_contraction
    {dS : X → X → ℝ} {dA dSA : X → ℝ} {π : X → X} {C₀ κ t R L : ℝ}
    (hC₀ : 0 ≤ C₀) (hκ : 0 < κ) (htR : t + 1 ≤ R)
    (hcontr : ∀ x y, dist x y < dA x → dist (π x) (π y) ≤ C₀)
    (hle : ∀ x y, dist x y ≤ dS x y)
    (hcmp : ∀ z, dSA z ≤ (1 + κ) * dA z + t)
    (hlip : ∀ x z, dSA x ≤ dSA z + dS x z)
    (σ : ℝ → X)
    (hσ : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ L → dS (σ s) (σ s') ≤ s' - s)
    (hR : R < dSA (σ 0))
    {s : ℝ} (hs0 : 0 ≤ s) (hsL : s ≤ L) (hs : s ≤ R - t - 1) :
    dist (π (σ 0)) (π (σ s)) ≤
      (Real.log (R - t) / Real.log (1 + 1 / κ) + 1) * C₀ := by
  obtain ⟨k, hk, hkq⟩ := exists_stage_count hκ (ρ := R - t) (by linarith)
  have := stage_bound hC₀ hκ.le (by linarith) hcontr hle hcmp hlip σ hσ hR k s hs0 hsL
    (by nlinarith)
  exact this.trans (mul_le_mul_of_nonneg_right hk hC₀)

end ThinPart

#print axioms ThinPart.log_contraction
