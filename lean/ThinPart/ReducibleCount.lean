import Mathlib

/-!
# Counting conjugates: the rate `max (a/2) b`

Abstract form of the count of reducible mapping classes.
If every counted element of length `≤ n` is `k g' k⁻¹` with `|k| ≈ r` and
`|g'| ≤ n - 2r`, where the `k`'s grow at rate `a` and the `g'`'s at rate `b`,
then the count grows at rate at most `max (a/2) b`, up to a linear factor.
-/

namespace ThinPart

open Finset

theorem conj_term_le {a b r T : ℝ} (hr : 0 ≤ r) (h : 2 * r ≤ T) :
    Real.exp (a * r) * Real.exp (b * (T - 2 * r)) ≤ Real.exp (max (a / 2) b * T) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : a / 2 ≤ max (a / 2) b := le_max_left _ _
  have h2 : b ≤ max (a / 2) b := le_max_right _ _
  have h3 : 0 ≤ T - 2 * r := by linarith
  have e1 : a * r ≤ max (a / 2) b * (2 * r) := by nlinarith
  have e2 : b * (T - 2 * r) ≤ max (a / 2) b * (T - 2 * r) :=
    mul_le_mul_of_nonneg_right h2 h3
  nlinarith

theorem conj_count {A B : ℕ → ℝ} {K a b N : ℝ} (n : ℕ) (hK : 0 ≤ K)
    (hA0 : ∀ r, 0 ≤ A r) (hA : ∀ r, A r ≤ K * Real.exp (a * r))
    (hB0 : ∀ s, 0 ≤ B s) (hB : ∀ s, B s ≤ K * Real.exp (b * s))
    (hN : N ≤ ∑ r ∈ range (n / 2 + 1), A r * B (n - 2 * r)) :
    N ≤ K ^ 2 * (n / 2 + 1 : ℕ) * Real.exp (max (a / 2) b * n) := by
  refine hN.trans ?_
  have hterm : ∀ r ∈ range (n / 2 + 1),
      A r * B (n - 2 * r) ≤ K ^ 2 * Real.exp (max (a / 2) b * n) := by
    intro r hr
    have hr' : 2 * r ≤ n := by
      have := mem_range.mp hr
      omega
    have hcast : ((n - 2 * r : ℕ) : ℝ) = (n : ℝ) - 2 * r := by
      rw [Nat.cast_sub hr']; push_cast; ring
    have h1 : A r * B (n - 2 * r) ≤
        (K * Real.exp (a * r)) * (K * Real.exp (b * ((n - 2 * r : ℕ) : ℝ))) :=
      mul_le_mul (hA r) (hB _) (hB0 _) (mul_nonneg hK (Real.exp_pos _).le)
    have h2 := conj_term_le (a := a) (b := b) (r := (r : ℝ)) (T := (n : ℝ))
      (Nat.cast_nonneg r) (by exact_mod_cast hr')
    rw [hcast] at h1
    calc A r * B (n - 2 * r)
        ≤ K ^ 2 * (Real.exp (a * r) * Real.exp (b * ((n : ℝ) - 2 * r))) := by
          refine h1.trans (le_of_eq ?_); ring
      _ ≤ K ^ 2 * Real.exp (max (a / 2) b * n) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
  calc ∑ r ∈ range (n / 2 + 1), A r * B (n - 2 * r)
      ≤ ∑ _r ∈ range (n / 2 + 1), K ^ 2 * Real.exp (max (a / 2) b * n) :=
        sum_le_sum hterm
    _ = K ^ 2 * (n / 2 + 1 : ℕ) * Real.exp (max (a / 2) b * n) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

end ThinPart

#print axioms ThinPart.conj_count
