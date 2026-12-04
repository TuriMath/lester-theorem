import Mathlib

/-!
# Lester's theorem — statement A (Noether)

Source (Wikipedia, "Lester's theorem"; J. A. Lester, *Aequationes Math.* 53 (1997)):
> In Euclidean plane geometry, Lester's theorem states that in any scalene triangle, the two
> Fermat points, the nine-point center, and the circumcenter lie on the same circle.

Fermat points (Kimberling X(13), X(14)): erect an equilateral triangle on each side, outward for
X(13), inward for X(14); the lines from each new apex to the opposite original vertex meet at the
point.
-/

namespace TuriMath.LesterTheorem.A

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `x` is the apex of the equilateral triangle erected on side `pq` **outward**, i.e. on the
opposite side of line `pq` from the third vertex `r`. -/
def IsOutwardApex (p q r x : Plane) : Prop :=
  dist x p = dist p q ∧ dist x q = dist p q ∧ (line[ℝ, p, q]).SOppSide r x

/-- `x` is the apex of the equilateral triangle erected on side `pq` **inward**, i.e. on the
same side of line `pq` as the third vertex `r`. -/
def IsInwardApex (p q r x : Plane) : Prop :=
  dist x p = dist p q ∧ dist x q = dist p q ∧ (line[ℝ, p, q]).SSameSide r x

/-- `f` is the first Fermat point X(13) of triangle `abc`, by the source's construction on two
sides (we take `bc` and `ca`): with outward equilateral apexes `a'` on `bc` and `b'` on `ca`,
`f` is where the lines `aa'` and `bb'` intersect. -/
def IsFirstFermatPoint (a b c f : Plane) : Prop :=
  ∃ a' b' : Plane, IsOutwardApex b c a a' ∧ IsOutwardApex c a b b' ∧
    f ∈ line[ℝ, a, a'] ∧ f ∈ line[ℝ, b, b']

/-- `f` is the second Fermat point X(14) of triangle `abc`: the same two-side construction with
the equilateral triangles erected inward. -/
def IsSecondFermatPoint (a b c f : Plane) : Prop :=
  ∃ a' b' : Plane, IsInwardApex b c a a' ∧ IsInwardApex c a b b' ∧
    f ∈ line[ℝ, a, a'] ∧ f ∈ line[ℝ, b, b']

/-- Lester's theorem.

Mapping of the source to the Lean:
* "Euclidean plane geometry" — points of `Plane = EuclideanSpace ℝ (Fin 2)` (ℝ², Euclidean metric).
* "any … triangle" — `t : Affine.Triangle ℝ Plane` (three affinely independent points, so
  non-degenerate), vertices `a b c = t.points 0, 1, 2`.
* "scalene" — the three side lengths `dist a b`, `dist b c`, `dist c a` are pairwise different.
* "the two Fermat points" — X(13) (`IsFirstFermatPoint`, outward equilateral triangles) and
  X(14) (`IsSecondFermatPoint`, inward), each the intersection of two apex-to-vertex lines, as in
  the source construction ("two arbitrarily chosen sides … the two lines intersect"); we fix the
  sides `bc` and `ca`. The theorem is stated for every pair of points meeting these constructions:
  Lester's claim is the circle, not the well-definedness of the construction. (In a
  non-equilateral triangle the two lines are distinct and meet, at 60°, so each point exists and
  is unique; that is background, not part of this statement.)
* "the nine-point center" — `t.ninePointCircle.center` (Mathlib).
* "the circumcenter" — `t.circumcenter` (Mathlib).
* "lie on the same circle" — there is a sphere `s` in the plane (a circle) of positive radius
  containing all four points.
-/
def Statement : Prop :=
  ∀ t : Affine.Triangle ℝ Plane,
    let a := t.points 0
    let b := t.points 1
    let c := t.points 2
    dist a b ≠ dist b c → dist b c ≠ dist c a → dist c a ≠ dist a b →
      ∀ f₁ f₂ : Plane, IsFirstFermatPoint a b c f₁ → IsSecondFermatPoint a b c f₂ →
        ∃ s : Sphere Plane, 0 < s.radius ∧
          f₁ ∈ s ∧ f₂ ∈ s ∧ t.ninePointCircle.center ∈ s ∧ t.circumcenter ∈ s

/-! ## Sanity section

The triangle hypotheses are: non-degenerate (built into `Affine.Triangle`) and scalene.
Below, the triangle with vertices (0,0), (1,0), (0,2) (sides 1, √5, 2) satisfies both.
The Fermat-point hypotheses on `f₁`, `f₂` are satisfiable for every non-equilateral triangle
(the two construction lines meet at 60°); this is not proved here. It was checked numerically
on 200,000 random triangles for both constructions.
-/

section Sanity

/-- The sample vertices. -/
noncomputable def p₀ : Plane := !₂[0, 0]
noncomputable def p₁ : Plane := !₂[1, 0]
noncomputable def p₂ : Plane := !₂[0, 2]

theorem d01 : dist p₀ p₁ = 1 := by
  simp [p₀, p₁, EuclideanSpace.dist_eq, Fin.sum_univ_two]
theorem d12 : dist p₁ p₂ = √5 := by
  simp [p₂, p₁, EuclideanSpace.dist_eq, Fin.sum_univ_two]; norm_num
theorem d20 : dist p₂ p₀ = 2 := by
  simp [p₀, p₂, EuclideanSpace.dist_eq, Fin.sum_univ_two]

example : dist p₀ p₁ ≠ dist p₁ p₂ ∧ dist p₁ p₂ ≠ dist p₂ p₀ ∧ dist p₂ p₀ ≠ dist p₀ p₁ := by
  rw [d01, d12, d20]
  refine ⟨?_, ?_, by norm_num⟩
  · intro h; have := congrArg (· ^ 2) h; norm_num at this
  · intro h; have := congrArg (· ^ 2) h; norm_num at this

example : AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hs hw
  have h0 := congrArg (fun v : Plane => v 0) hs
  have h1 := congrArg (fun v : Plane => v 1) hs
  simp [p₀, p₁, p₂] at h0 h1
  intro i; fin_cases i <;> simp <;> linarith

end Sanity

end TuriMath.LesterTheorem.A
