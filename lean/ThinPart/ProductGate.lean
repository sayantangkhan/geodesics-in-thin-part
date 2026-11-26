import ThinPart.TaxedExtension

/-!
# The taxed product formula and the gate property imply the tax hypothesis

This file checks the step sketched in `notes/tax-hypothesis.tex`: Conjectures P and G
give the hypothesis `tax` of `ThinPart.TaxedExtension`, for one taxed point `x` with base
point `w` and one point `y` outside the confinement region.

* `M0` is the zero-progress slice of the minimal set of `ψ`;
* `Φ` is the distance formula `s ↦ Φ(s, n)` for the fixed amount of progress of `x`;
  it is nondecreasing and `Φ s - s` is nonincreasing;
* `hP` is Conjecture P at `x`: `d(x, e) = Φ(d(w, e))` up to `K`, for `e` in the slice;
* `hG` is Conjecture G at `(x, y)`: the route from `x` to `y` passes through a point `e`
  of the slice, up to `K`;
* `g` is the gate through which the base point `w` reaches the axis `A`;
* `hsep` says `y` is far enough from the slice, compared with the distance from the gate
  to the axis.  This is what "outside the confinement region" means quantitatively.
-/

namespace ThinPart

open Metric

variable {X : Type*} [PseudoMetricSpace X]

theorem tax_of_product_gate {A M0 : Set X} {Φ : ℝ → ℝ} {K : ℝ} {x w y g : X}
    (hmono : ∀ s s', s ≤ s' → Φ s ≤ Φ s')
    (hanti : ∀ s s', s ≤ s' → Φ s' - s' ≤ Φ s - s)
    (hP : ∀ e ∈ M0, |dist x e - Φ (dist w e)| ≤ K)
    (hG : ∃ e ∈ M0, dist x e + dist e y - K ≤ dist x y)
    (hg : g ∈ M0) (hgate : dist w g + infDist g A ≤ infDist w A + K)
    (hsep : ∀ e ∈ M0, infDist g A + 3 * K ≤ dist e y) :
    infDist x A ≤ dist x y ∨
      infDist x A - infDist w A ≤ dist x y - dist w y + 4 * K := by
  obtain ⟨e, he, hGe⟩ := hG
  have hPe := abs_le.mp (hP e he)
  have hPg := abs_le.mp (hP g hg)
  have hXA : infDist x A ≤ infDist g A + dist x g := infDist_le_infDist_add_dist
  rcases le_total (dist w g) (dist w e) with h | h
  · left
    have h1 := hmono _ _ h
    have h2 := hsep e he
    linarith
  · right
    have h1 := hanti _ _ h
    have tri := dist_triangle w e y
    linarith

end ThinPart
