import Mathlib

/-!
# Divergence from sub-multiplicativity

`β n` stands for the smoothed, normalized annulus count
`β n = ∑ i ≤ n, a (n - i) * exp (-δ (n - i)) * exp (-θ i)`.

Statistical convex-cocompactness gives `β (n + m) ≤ C * β n * β m`
(cut a geodesic at time `n`; if the cut falls in a concave excursion, the
excursion is paid for by the gap `δ - ω(O) > θ`).  That `δ` is the critical
exponent gives that `β` does not decay exponentially.

Conclusion: `β n ≥ 1 / C` for all `n`, so the series diverges.
No contraction hypothesis is used.
-/

namespace ThinPart

theorem submult_lower_bound {β : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hβ : ∀ n, 0 ≤ β n)
    (hsub : ∀ n m, β (n + m) ≤ C * β n * β m)
    (hcrit : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ K : ℝ, ∃ n, K * ρ ^ n < β n) :
    ∀ k, 1 / C ≤ β k := by
  intro k
  by_contra hk
  rw [not_le] at hk
  have hCk : C * β k < 1 := by
    have := mul_lt_mul_of_pos_left hk hC
    rwa [mul_one_div_cancel hC.ne'] at this
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- then β vanishes identically
    obtain ⟨n, hn⟩ := hcrit (1 / 2) (by norm_num) (by norm_num) 0
    have h := hsub n 0
    simp only [add_zero, zero_mul] at h hn
    have : β n * (1 - C * β 0) ≤ 0 := by nlinarith
    have h1 : 0 < 1 - C * β 0 := by linarith
    nlinarith
  · set q : ℝ := max (C * β k) (1 / 2) with hq
    have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hq1 : q < 1 := max_lt hCk (by norm_num)
    have hqk : C * β k ≤ q := le_max_left _ _
    -- geometric decay along multiples of k
    have hmult : ∀ j : ℕ, 1 ≤ j → C * β (k * j) ≤ q ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => simpa using hqk
      | succ j _ ih =>
        have h := hsub (k * j) k
        have hC' : 0 ≤ C * β (k * j) := mul_nonneg hC.le (hβ _)
        calc C * β (k * (j + 1)) = C * β (k * j + k) := by ring_nf
          _ ≤ C * (C * β (k * j) * β k) := mul_le_mul_of_nonneg_left h hC.le
          _ = (C * β (k * j)) * (C * β k) := by ring
          _ ≤ q ^ j * q := mul_le_mul ih hqk (mul_nonneg hC.le (hβ _)) (pow_nonneg hq0.le _)
          _ = q ^ (j + 1) := by ring
    set M : ℝ := ∑ r ∈ Finset.range k, β r with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun r _ => hβ r
    have hrM : ∀ r, r < k → β r ≤ M := fun r hr =>
      Finset.single_le_sum (fun i _ => hβ i) (Finset.mem_range.mpr hr)
    have hdecay : ∀ j r, r < k → β (k * j + r) ≤ M * q ^ j := by
      intro j r hr
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using hrM r hr
      · have h := hsub (k * j) r
        calc β (k * j + r) ≤ C * β (k * j) * β r := h
          _ ≤ q ^ j * M := mul_le_mul (hmult j hj) (hrM r hr) (hβ _) (pow_nonneg hq0.le _)
          _ = M * q ^ j := mul_comm _ _
    -- convert to decay in n
    set ρ : ℝ := q ^ ((1 : ℝ) / k) with hρ
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq0 _
    have hρ1 : ρ < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
    have hρk : ρ ^ k = q := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      rw [one_div, inv_mul_cancel₀ hkR.ne', Real.rpow_one]
    obtain ⟨n, hn⟩ := hcrit ρ hρ0 hρ1 (M / ρ ^ k)
    have hb := hdecay (n / k) (n % k) (Nat.mod_lt n hkpos)
    rw [Nat.div_add_mod] at hb
    have hpow : q ^ (n / k) * ρ ^ k ≤ ρ ^ n := by
      have h1 : q ^ (n / k) = ρ ^ (k * (n / k)) := by rw [pow_mul, hρk]
      have h2 : ρ ^ k ≤ ρ ^ (n % k) :=
        pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.mod_lt n hkpos).le
      calc q ^ (n / k) * ρ ^ k ≤ ρ ^ (k * (n / k)) * ρ ^ (n % k) := by
            rw [h1]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hρ0.le _)
        _ = ρ ^ n := by rw [← pow_add, Nat.div_add_mod]
    have hρkpos : 0 < ρ ^ k := pow_pos hρ0 k
    have : M * q ^ (n / k) ≤ M / ρ ^ k * ρ ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρkpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow hM0
    linarith

/-- The series `∑ β n` diverges. -/
theorem not_summable_of_submult {β : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hβ : ∀ n, 0 ≤ β n)
    (hsub : ∀ n m, β (n + m) ≤ C * β n * β m)
    (hcrit : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ K : ℝ, ∃ n, K * ρ ^ n < β n) :
    ¬ Summable β := by
  intro hs
  have hlb := submult_lower_bound hC hβ hsub hcrit
  have ht := hs.tendsto_atTop_zero
  have hpos : 0 < 1 / C := by positivity
  have := (ht.eventually (gt_mem_nhds hpos)).exists
  obtain ⟨n, hn⟩ := this
  exact absurd (hlb n) (not_le.mpr hn)

end ThinPart

#print axioms ThinPart.not_summable_of_submult
