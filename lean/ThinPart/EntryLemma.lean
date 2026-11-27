import Mathlib

/-!
# Pieces of the entry lemma

* `far_path_projection`: a path that stays at height `≥ H` above a strongly
  contracting set moves its projection by at most `C₀ (2 · length / H + 1)`.
* `entry_arith`: the absorption step.  If the middle part of a geodesic has
  length `ℓ ≤ (1+κ) Δm + B`, stays at height `≥ H = 4 C₀ (1+κ)`, and moves the
  projection by `Δm`, then `Δm ≤ B / (1+κ) + 2 C₀`.
-/

namespace ThinPart

variable {X : Type*} [PseudoMetricSpace X]

theorem far_path_projection {π : X → X} {dA : X → ℝ} {C₀ H a b : ℝ}
    (hH : 0 < H) (hC₀ : 0 ≤ C₀)
    (hcontr : ∀ x y, dist x y < dA x → dist (π x) (π y) ≤ C₀)
    (σ : ℝ → X)
    (hσ : ∀ s s', a ≤ s → s ≤ s' → s' ≤ b → dist (σ s) (σ s') ≤ s' - s)
    (hfar : ∀ s, a ≤ s → s ≤ b → H ≤ dA (σ s)) (hab : a ≤ b) :
    dist (π (σ a)) (π (σ b)) ≤ C₀ * (2 * (b - a) / H + 1) := by
  have key : ∀ n : ℕ, ∀ s, a ≤ s → s ≤ b → s - a ≤ n * (H / 2) →
      dist (π (σ a)) (π (σ s)) ≤ n * C₀ := by
    intro n
    induction n with
    | zero =>
      intro s hs _ h
      have : s = a := by simp at h; linarith
      subst this; simp
    | succ n ih =>
      intro s hs hsb h
      push_cast at h ⊢
      by_cases hc : s - a ≤ n * (H / 2)
      · have := ih s hs hsb hc
        nlinarith
      · rw [not_le] at hc
        set s' : ℝ := max a (s - H / 2) with hs'
        have h1 : a ≤ s' := le_max_left _ _
        have h2 : s' ≤ s := max_le hs (by linarith)
        have h3 : s' - a ≤ n * (H / 2) := by
          have hn : (0 : ℝ) ≤ n * (H / 2) := by positivity
          rcases max_cases a (s - H / 2) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [hs', he] <;> linarith
        have h4 : s - s' ≤ H / 2 := by
          have : s - H / 2 ≤ s' := le_max_right _ _
          linarith
        have h5 := ih s' h1 (h2.trans hsb) h3
        have h6 : dist (σ s') (σ s) < dA (σ s') := by
          have := hσ s' s h1 h2 hsb
          have := hfar s' h1 (h2.trans hsb)
          linarith
        have h7 := hcontr _ _ h6
        have := dist_triangle (π (σ a)) (π (σ s')) (π (σ s))
        linarith
  set n := ⌈2 * (b - a) / H⌉₊ with hn
  have hn1 : 2 * (b - a) / H ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < 2 * (b - a) / H + 1 :=
    Nat.ceil_lt_add_one (by have : 0 ≤ b - a := by linarith
                            positivity)
  have hle : b - a ≤ n * (H / 2) := by
    rw [div_le_iff₀ hH] at hn1; linarith
  have := key n b hab le_rfl hle
  calc dist (π (σ a)) (π (σ b)) ≤ n * C₀ := this
    _ ≤ (2 * (b - a) / H + 1) * C₀ := mul_le_mul_of_nonneg_right hn2.le hC₀
    _ = C₀ * (2 * (b - a) / H + 1) := mul_comm _ _

theorem entry_arith {C₀ κ B ℓ Δm : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ)
    (hproj : Δm ≤ C₀ * (2 * ℓ / (4 * C₀ * (1 + κ)) + 1))
    (hlen : ℓ ≤ (1 + κ) * Δm + B) :
    Δm ≤ B / (1 + κ) + 2 * C₀ := by
  have h1κ : 0 < 1 + κ := by linarith
  have h : C₀ * (2 * ℓ / (4 * C₀ * (1 + κ)) + 1) = ℓ / (2 * (1 + κ)) + C₀ := by
    field_simp; ring
  rw [h] at hproj
  have h2 : ℓ / (2 * (1 + κ)) ≤ Δm / 2 + B / (2 * (1 + κ)) := by
    rw [div_le_iff₀ (by positivity)]
    have : (Δm / 2 + B / (2 * (1 + κ))) * (2 * (1 + κ)) = (1 + κ) * Δm + B := by
      field_simp
    linarith
  have h3 : B / (2 * (1 + κ)) = B / (1 + κ) / 2 := by field_simp
  linarith

end ThinPart

#print axioms ThinPart.far_path_projection
#print axioms ThinPart.entry_arith
