import Mathlib

/-!
# Exponential genericity transfers from the ambient metric

`ncT R`, `NT R` : numbers of non-contracting / all orbit points in the ambient
(Teichmüller) ball of radius `R`;  `ncS R`, `NS R` : the same for the induced
path metric `d_S`, where `d_T ≤ d_S ≤ (1+κ) d_T + t`.

Inputs: the two ball inclusions, growth tightness of non-contracting elements
in the ambient metric (gap `c₀`), and the ambient lower bound `NT r ≥ c e^{δ r}`.
Conclusion: if `δ κ / (1+κ) < c₀` then non-contracting elements are
exponentially negligible in `d_S`-balls.
-/

namespace ThinPart

theorem generic_transfer {ncT NT ncS NS : ℝ → ℝ} {C c δ c₀ κ t : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hκ : 0 ≤ κ)
    (hincl : ∀ R, ncS R ≤ ncT R)                       -- d_T ≤ d_S
    (hball : ∀ R, NT ((R - t) / (1 + κ)) ≤ NS R)       -- d_S ≤ (1+κ) d_T + t
    (htight : ∀ R, ncT R ≤ C * Real.exp ((δ - c₀) * R))
    (hlow : ∀ r, c * Real.exp (δ * r) ≤ NT r)
    (hsmall : δ * κ / (1 + κ) < c₀) :
    ∃ η > 0, ∃ K, ∀ R, ncS R ≤ K * Real.exp (-η * R) * NS R := by
  have h1κ : 0 < 1 + κ := by linarith
  refine ⟨c₀ - δ * κ / (1 + κ), by linarith, C / c * Real.exp (δ * t / (1 + κ)), fun R => ?_⟩
  set η := c₀ - δ * κ / (1 + κ)
  have hNS : c * Real.exp (δ * ((R - t) / (1 + κ))) ≤ NS R := (hlow _).trans (hball R)
  have hexp : Real.exp ((δ - c₀) * R) =
      Real.exp (δ * t / (1 + κ)) * Real.exp (-η * R) * Real.exp (δ * ((R - t) / (1 + κ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [η]
    field_simp
    ring
  calc ncS R ≤ ncT R := hincl R
    _ ≤ C * Real.exp ((δ - c₀) * R) := htight R
    _ = C / c * Real.exp (δ * t / (1 + κ)) * Real.exp (-η * R) *
          (c * Real.exp (δ * ((R - t) / (1 + κ)))) := by
        rw [hexp]; field_simp
    _ ≤ C / c * Real.exp (δ * t / (1 + κ)) * Real.exp (-η * R) * NS R := by
        apply mul_le_mul_of_nonneg_left hNS
        have := div_nonneg hC hc.le
        positivity

end ThinPart

#print axioms ThinPart.generic_transfer
