import Mathlib

/-!
# Good points: when a geodesic of the restricted metric must pass near the axis

Two distance functions on the same set: `d` (the Teichmüller metric) and `d'` (the induced
path metric on the one-sided thick region), with `d ≤ d'`.  They are plain functions here,
with the properties we use stated as hypotheses.

Call a point `u` *good* for an axis point `a₀` if reaching `a₀` from `u` costs no tax:
`d' u a₀ ≤ d u a₀ + c₁`.  The results of this file say:

* `untaxed_of_good`: if `u` and `v` are good for an axis point between their projections,
  then the pair `(u, v)` is untaxed: `d' u v ≤ d u v + K`;
* `roughGeodesic_of_untaxed`: a `d'`-geodesic between an untaxed pair is a rough geodesic
  for `d`, with *additive* error only;
* `far_point_outside_ball`: so, by the Morse property of the axis for additive rough
  geodesics (a hypothesis; it follows from Minsky's contraction theorem), a `d'`-geodesic
  from `x` to `y` carrying two such good points passes near the axis, and therefore `y`
  is not in the ball about `x` that just misses the axis.

Consequence for the induction: a `d'`-geodesic can only fail to pass near the axis if, on
one side, *every* one of its points is taxed, i.e. lies in the shadow of a one-sided wall.
-/

namespace ThinPart

variable {X : Type*}

/-- Two points that are good for an axis point between their projections form an untaxed
pair.  `hRT` is the reverse triangle inequality for the Teichmüller metric. -/
theorem untaxed_of_good {d d' : X → X → ℝ} {u v a₀ : X} {c c₁ : ℝ}
    (htri' : ∀ p q r, d' p r ≤ d' p q + d' q r)
    (hu : d' u a₀ ≤ d u a₀ + c₁) (hv : d' a₀ v ≤ d a₀ v + c₁)
    (hRT : d u a₀ + d a₀ v ≤ d u v + c) :
    d' u v ≤ d u v + (c + 2 * c₁) := by
  have := htri' u a₀ v
  linarith

/-- A `d'`-geodesic between an untaxed pair is a `(1, K)`-rough geodesic for `d`. -/
theorem roughGeodesic_of_untaxed {d d' : X → X → ℝ} {σ : ℝ → X} {a b K : ℝ}
    (hle : ∀ p q, d p q ≤ d' p q)
    (htri : ∀ p q r, d p r ≤ d p q + d q r)
    (hσ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → d' (σ s) (σ t) = t - s)
    (hunt : d' (σ a) (σ b) ≤ d (σ a) (σ b) + K) :
    ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      t - s - K ≤ d (σ s) (σ t) ∧ d (σ s) (σ t) ≤ t - s := by
  intro s t has hst htb
  have hab : a ≤ b := has.trans (hst.trans htb)
  refine ⟨?_, ?_⟩
  · have h1 := htri (σ a) (σ s) (σ b)
    have h2 := htri (σ s) (σ t) (σ b)
    have h3 := hle (σ a) (σ s)
    have h4 := hle (σ t) (σ b)
    rw [hσ a s le_rfl has (hst.trans htb)] at h3
    rw [hσ t b (has.trans hst) htb le_rfl] at h4
    have h5 := hσ a b le_rfl hab le_rfl
    linarith
  · have := hle (σ s) (σ t)
    rw [hσ s t has hst htb] at this
    exact this

/-- **A geodesic with good points on both sides passes near the axis, so its far endpoint
is outside the ball that just misses the axis.**

`σ` is a `d'`-geodesic from `x = σ 0` to `y = σ L`; `σ a` and `σ b` are good for the axis
point `a₀`; `distA` is the `d'`-distance to the axis; `hMorse` is the Morse property of the
axis for `(1, K)`-rough geodesics of `d` between `σ a` and `σ b`. -/
theorem far_point_outside_ball {d d' : X → X → ℝ} {distA : X → ℝ} {σ : ℝ → X} {a₀ : X}
    {a b L c c₁ R₀ : ℝ}
    (hle : ∀ p q, d p q ≤ d' p q)
    (htri : ∀ p q r, d p r ≤ d p q + d q r)
    (htri' : ∀ p q r, d' p r ≤ d' p q + d' q r)
    (hdistA : ∀ p q, distA p ≤ d' p q + distA q)
    (hσ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → d' (σ s) (σ t) = t - s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (hgood_a : d' (σ a) a₀ ≤ d (σ a) a₀ + c₁) (hgood_b : d' a₀ (σ b) ≤ d a₀ (σ b) + c₁)
    (hRT : d (σ a) a₀ + d a₀ (σ b) ≤ d (σ a) (σ b) + c)
    (hMorse : (∀ s t, a ≤ s → s ≤ t → t ≤ b →
        t - s - (c + 2 * c₁) ≤ d (σ s) (σ t) ∧ d (σ s) (σ t) ≤ t - s) →
      ∃ s, a ≤ s ∧ s ≤ b ∧ distA (σ s) ≤ R₀) :
    distA (σ 0) - R₀ ≤ d' (σ 0) (σ L) := by
  have hunt := untaxed_of_good htri' hgood_a hgood_b hRT
  have hσ' : ∀ s t, a ≤ s → s ≤ t → t ≤ b → d' (σ s) (σ t) = t - s :=
    fun s t has hst htb => hσ s t (ha.trans has) hst (htb.trans hb)
  obtain ⟨s, has, hsb, hs⟩ := hMorse (roughGeodesic_of_untaxed hle htri hσ' hunt)
  have h1 := hdistA (σ 0) (σ s)
  have h2 := hσ 0 s le_rfl (ha.trans has) (hsb.trans hb)
  have h3 := hσ 0 L le_rfl (ha.trans (hab.trans hb)) le_rfl
  linarith

end ThinPart
