import Mathlib

/-!
# The confinement lemma, in abstract form

This file checks the confinement step used in the sup-metric model of
`(T^-_eps(N), d_eps)`.  Informally:

> Let `ψ` be a mapping class that is pseudo-Anosov on a subsurface `Z`.  If a point `w`
> has subsurface projection to `Z` close to that of the axis, and some curve `γ'` that
> crosses `Z` and is combinatorially close to the axis is short at `ψ ^ n • w`, then `|n|`
> is bounded.  So once a point has made a lot of `ψ`-progress, no staircase curve that
> crosses the support of `ψ` can be short there.

Nothing about Teichmüller theory is proved here.  The geometric inputs are *hypotheses*,
bundled in `SubsurfaceProjection`:

* `equivariant`: subsurface projection commutes with the mapping class group
  (true by construction of the projection);
* `pin`: a curve that crosses `Z` and is short at `x` lies within `B` of the projection
  of `x` to the curve complex of `Z` (Masur–Minsky; Rafi's description of short curves);
* `loxodromic`: `ψ` moves every point of the curve complex of `Z` by at least `c * |n|`
  under `ψ ^ n` (Masur–Minsky: a pseudo-Anosov has positive stable translation length).

The remaining input, used as a hypothesis of the theorems, is *bounded combinatorics*:
the staircase curves all project within `D` of a fixed point `a₀` of the curve complex
of `Z` (the projection of the thick axis).
-/

namespace ThinPart

/-- Abstract subsurface projection data for one subsurface `Z` and one mapping class `ψ`.

* `X` plays the role of Teichmüller space;
* `Curve` is the set of simple closed curves;
* `P` is the curve complex of `Z`;
* `G` is the group of mapping classes preserving `Z`. -/
structure SubsurfaceProjection (G X Curve P : Type*) [Group G] [MulAction G X]
    [MulAction G P] [PseudoMetricSpace P] where
  /-- Projection of a point of Teichmüller space to the curve complex of `Z`. -/
  πX : X → P
  /-- Projection of a curve to the curve complex of `Z`. -/
  πC : Curve → P
  /-- `short x γ`: the curve `γ` is short at `x`. -/
  short : X → Curve → Prop
  /-- `crosses γ`: the curve `γ` crosses `Z` essentially. -/
  crosses : Curve → Prop
  /-- The mapping class making progress in `Z`. -/
  ψ : G
  /-- Pinning constant. -/
  B : ℝ
  /-- Translation length of `ψ` on the curve complex of `Z`. -/
  c : ℝ
  equivariant : ∀ (g : G) (x : X), πX (g • x) = g • πX x
  pin : ∀ (x : X) (γ : Curve), crosses γ → short x γ → dist (πX x) (πC γ) ≤ B
  loxodromic : ∀ (n : ℤ) (a : P), c * |(n : ℝ)| ≤ dist ((ψ ^ n) • a) a

variable {G X Curve P : Type*} [Group G] [MulAction G X] [MulAction G P]
  [PseudoMetricSpace P] (S : SubsurfaceProjection G X Curve P)

namespace SubsurfaceProjection

/-- **Confinement lemma.**  If the projection of `w` is within `r` of `a₀`, and a curve
`γ'` crossing `Z` whose projection is within `D` of `a₀` is short at `ψ ^ n • w`, then
`c * |n| ≤ r + D + B`. -/
theorem confinement {w : X} {γ' : Curve} {a₀ : P} {r D : ℝ} {n : ℤ}
    (hw : dist (S.πX w) a₀ ≤ r) (hcross : S.crosses γ') (hD : dist (S.πC γ') a₀ ≤ D)
    (hshort : S.short ((S.ψ ^ n) • w) γ') :
    S.c * |(n : ℝ)| ≤ r + D + S.B := by
  have hlox := S.loxodromic n (S.πX w)
  rw [← S.equivariant] at hlox
  have hpin := S.pin _ _ hcross hshort
  have htri := dist_triangle4 (S.πX ((S.ψ ^ n) • w)) (S.πC γ') a₀ (S.πX w)
  have hw' : dist a₀ (S.πX w) ≤ r := by rwa [dist_comm]
  linarith

/-- The same statement as a bound on `|n|`, when `ψ` has positive translation length. -/
theorem abs_progress_le {w : X} {γ' : Curve} {a₀ : P} {r D : ℝ} {n : ℤ} (hc : 0 < S.c)
    (hw : dist (S.πX w) a₀ ≤ r) (hcross : S.crosses γ') (hD : dist (S.πC γ') a₀ ≤ D)
    (hshort : S.short ((S.ψ ^ n) • w) γ') :
    |(n : ℝ)| ≤ (r + D + S.B) / S.c := by
  rw [le_div_iff₀ hc, mul_comm]
  exact S.confinement hw hcross hD hshort

/-- **Confinement, contrapositive form.**  Let `stair` be a family of curves crossing `Z`
whose projections all lie within `D` of `a₀` (bounded combinatorics of the axis).  If
`w` projects within `r` of `a₀` and `ψ ^ n` has made more than `r + D + B` worth of
progress, then no curve of the family is short at `ψ ^ n • w`. -/
theorem no_staircase_curve_short {stair : Set Curve} {w : X} {a₀ : P} {r D : ℝ} {n : ℤ}
    (hstair : ∀ γ ∈ stair, S.crosses γ ∧ dist (S.πC γ) a₀ ≤ D)
    (hw : dist (S.πX w) a₀ ≤ r) (hn : r + D + S.B < S.c * |(n : ℝ)|) :
    ∀ γ ∈ stair, ¬ S.short ((S.ψ ^ n) • w) γ := by
  intro γ hγ hshort
  obtain ⟨hcross, hD⟩ := hstair γ hγ
  exact absurd (S.confinement hw hcross hD hshort) (not_le.mpr hn)

/-- **Two-point form.**  If `γ` is short at `w`, `γ'` is short at `ψ ^ n • w`, both cross
`Z`, and their projections are within `D`, then `c * |n| ≤ D + 2 * B`.  No basepoint is
needed: the curve `γ` pins the projection of `w`. -/
theorem progress_between_short_curves {w : X} {γ γ' : Curve} {D : ℝ} {n : ℤ}
    (hγ : S.crosses γ) (hγ' : S.crosses γ') (hD : dist (S.πC γ') (S.πC γ) ≤ D)
    (hw : S.short w γ) (hshort : S.short ((S.ψ ^ n) • w) γ') :
    S.c * |(n : ℝ)| ≤ D + 2 * S.B := by
  have h := S.confinement (S.pin _ _ hγ hw) hγ' hD hshort
  linarith

end SubsurfaceProjection

end ThinPart
