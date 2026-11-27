import Mathlib

/-!
# The gate property from quasi-convexity along progress

Conjecture G of `notes/tax-hypothesis.tex` says: to get from a point `x` of the minimal
set `M` of `ψ` with a lot of `ψ`-progress to a point `y` with none, one passes (up to an
additive constant) through the zero-progress slice `M0` of `M`.

This file proves that G follows from a *quasi-convexity* statement:

> (QC) a geodesic that starts in `M` stays within `K` of `M` for as long as its progress
> has not yet come down to the level of its endpoint.

The other inputs are that progress `P` is coarsely Lipschitz, and that `M0` contains the
points of `M` whose progress is within `R0` of that of `y`.

So G is not a separate conjecture: it is a quasi-convexity property of the minimal set.
-/

namespace ThinPart

variable {X : Type*} [PseudoMetricSpace X]

/-- **Quasi-convexity along progress implies the gate property.**
`σ` is a geodesic of length `L` from `x = σ 0` to `y = σ L`. -/
theorem gate_of_quasiconvex {M M0 : Set X} {P : X → ℝ} {σ : ℝ → X} {L lam c0 r K R0 : ℝ}
    (hσ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → dist (σ s) (σ t) = t - s)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hlam : 0 ≤ lam) (hK : 0 ≤ K)
    (hP : ∀ a b, |P a - P b| ≤ lam * dist a b + c0)
    (hstart : σ 0 ∈ M)
    (hQC : ∀ t, 0 ≤ t → t ≤ L → (∀ s, 0 ≤ s → s ≤ t → P (σ L) + r < P (σ s)) →
      ∃ m ∈ M, dist (σ t) m ≤ K)
    (hR0 : r + 2 * lam + lam * K + 2 * c0 ≤ R0)
    (hM0 : ∀ m ∈ M, P m ≤ P (σ L) + R0 → m ∈ M0) :
    ∃ e ∈ M0, dist (σ 0) e + dist e (σ L) ≤ dist (σ 0) (σ L) + 2 * K := by
  have hxy : dist (σ 0) (σ L) = L := by rw [hσ 0 L le_rfl hL le_rfl]; ring
  have hc0 : 0 ≤ c0 := by
    have h := hP (σ 0) (σ 0)
    simp only [sub_self, abs_zero, dist_self, mul_zero, zero_add] at h
    exact h
  by_cases h0 : P (σ L) + r < P (σ 0)
  · -- the set of times up to which progress has stayed above the endpoint's level
    set T : Set ℝ := {t | 0 ≤ t ∧ t ≤ L ∧ ∀ s, 0 ≤ s → s ≤ t → P (σ L) + r < P (σ s)} with hT
    have h0T : (0 : ℝ) ∈ T := by
      refine ⟨le_rfl, hL, fun s hs0 hs => ?_⟩
      have : s = 0 := le_antisymm hs hs0
      rw [this]; exact h0
    have hne : T.Nonempty := ⟨0, h0T⟩
    have hbdd : BddAbove T := ⟨L, fun t ht => ht.2.1⟩
    have hstar0 : 0 ≤ sSup T := le_csSup hbdd h0T
    have hstarL : sSup T ≤ L := csSup_le hne (fun t ht => ht.2.1)
    obtain ⟨t₁, ht₁T, ht₁⟩ := exists_lt_of_lt_csSup hne (show sSup T - 1 < sSup T by linarith)
    obtain ⟨ht₁0, ht₁L, hgood⟩ := ht₁T
    have ht₁le : t₁ ≤ sSup T := le_csSup hbdd ⟨ht₁0, ht₁L, hgood⟩
    -- shortly after `sSup T` progress has come down
    have hbad : ∃ s, 0 ≤ s ∧ s ≤ min (sSup T + 1) L ∧ P (σ s) ≤ P (σ L) + r := by
      by_contra hcon
      push Not at hcon
      have hmem : min (sSup T + 1) L ∈ T :=
        ⟨le_min (by linarith) hL, min_le_right _ _, fun s hs0 hs => hcon s hs0 hs⟩
      have hle : min (sSup T + 1) L ≤ sSup T := le_csSup hbdd hmem
      rcases le_total (sSup T + 1) L with h | h
      · rw [min_eq_left h] at hle; linarith
      · rw [min_eq_right h] at hle hmem
        have := hmem.2.2 L hL le_rfl
        linarith
    obtain ⟨s₂, hs₂0, hs₂, hPs₂⟩ := hbad
    have hs₂L : s₂ ≤ L := hs₂.trans (min_le_right _ _)
    have hs₂up : s₂ ≤ sSup T + 1 := hs₂.trans (min_le_left _ _)
    have ht₁s₂ : t₁ ≤ s₂ := by
      by_contra hcon
      have := hgood s₂ hs₂0 (le_of_lt (not_le.mp hcon))
      linarith
    obtain ⟨m, hmM, hm⟩ := hQC t₁ ht₁0 ht₁L hgood
    have hd12 : dist (σ t₁) (σ s₂) = s₂ - t₁ := hσ t₁ s₂ ht₁0 ht₁s₂ hs₂L
    have hP1 := (abs_le.mp (hP (σ t₁) (σ s₂))).2
    have hP2 := (abs_le.mp (hP m (σ t₁))).2
    have hmul1 : lam * dist (σ t₁) (σ s₂) ≤ lam * 2 :=
      mul_le_mul_of_nonneg_left (by rw [hd12]; linarith) hlam
    have hmul2 : lam * dist m (σ t₁) ≤ lam * K :=
      mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hm) hlam
    refine ⟨m, hM0 m hmM (by linarith), ?_⟩
    have hd1 : dist (σ 0) (σ t₁) = t₁ := by rw [hσ 0 t₁ le_rfl ht₁0 ht₁L]; ring
    have hd2 : dist (σ t₁) (σ L) = L - t₁ := hσ t₁ L ht₁0 ht₁L le_rfl
    have tri1 := dist_triangle (σ 0) (σ t₁) m
    have tri2 := dist_triangle m (σ t₁) (σ L)
    rw [dist_comm m (σ t₁)] at tri2
    linarith
  · -- progress is already at the endpoint's level at the start
    refine ⟨σ 0, hM0 _ hstart (by nlinarith [mul_nonneg hlam hK, not_lt.mp h0]), ?_⟩
    simp only [dist_self, zero_add]
    linarith

end ThinPart
