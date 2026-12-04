import Mathlib

/-!
# Lester's theorem — statement B (Gauss, blind formalizer B)

Source (Wikipedia, "Lester's theorem"; J. A. Lester, *Aequationes Math.* 53 (1997)):
> In Euclidean plane geometry, Lester's theorem states that in any scalene triangle, the two
> Fermat points, the nine-point center, and the circumcenter lie on the same circle.

Fermat points (Wikipedia, "Fermat point", Construction; Kimberling X(13), X(14)):
> 1. Construct an equilateral triangle on each of two arbitrarily chosen sides of the given
>    triangle.
> 2. Draw a line from each new vertex to the opposite vertex of the original triangle.
> 3. The two lines intersect at the Fermat point.
(outward equilateral triangles give X(13), inward ones give X(14) — issue notes.)

This version is deliberately elementary: points are coordinate pairs in `ℝ × ℝ`, and every
geometric notion is spelled out with polynomial (in)equalities in the coordinates.  We never use
the `dist` of `ℝ × ℝ` (that is the sup metric); `sqDist` below is the Euclidean squared distance.

## Mapping from the source to the Lean

* "Euclidean plane"                → points are `ℝ × ℝ`, Euclidean squared distance `sqDist`.
* "triangle" (non-degenerate)      → `cross A B C ≠ 0` (A, B, C not collinear).
* "scalene"                        → the three squared side lengths `|AB|², |BC|², |CA|²` are
                                     pairwise different.
* "equilateral triangle on side BC, erected outward" → apex `A₁` with `|A₁B|² = |A₁C|² = |BC|²`
                                     and `A₁` strictly on the other side of line `BC` from `A`
                                     (`cross B C A₁ * cross B C A < 0`); likewise `B₁` on side `CA`.
* "erected inward"                 → apex `A₂` (resp. `B₂`) with the same side lengths, strictly on
                                     the same side of line `BC` (resp. `CA`) as `A` (resp. `B`).
* "two arbitrarily chosen sides"   → sides `BC` and `CA` (the vertices are universally quantified,
                                     so this is no loss of generality).
* "line from each new vertex to the opposite vertex; the two lines intersect at the Fermat
  point"                           → the conclusion asserts there is `F₁` on line `A A₁` and on
                                     line `B B₁` (first Fermat point X(13)) and `F₂` on line
                                     `A A₂` and on line `B B₂` (second Fermat point X(14)).
                                     "X on line PQ" is `cross P Q X = 0`; here `P ≠ Q` always
                                     holds (apex `A₁`/`A₂` ≠ `A`, for `A₂` by scalenity), and the
                                     two lines are distinct, so such `F₁`, `F₂` are unique: "the"
                                     Fermat points.  Existence is part of the claim ("the two
                                     lines intersect"), not an assumption.  Only two of the three
                                     lines are used, as in the source construction.
* "circumcenter"                   → `O` with `|OA|² = |OB|² = |OC|²`.
* "nine-point center"              → `N`, the centre of the nine-point circle, i.e. the point
                                     equidistant from the three side midpoints.
* "lie on the same circle"         → (for those `F₁`, `F₂`) there are a centre `P` and a squared
                                     radius `ρ > 0` with `|PF₁|² = |PF₂|² = |PO|² = |PN|² = ρ`.

Remark: for every non-degenerate triangle the two lines in each construction do meet
(numerically checked on thousands of random triangles; X(13), X(14) are always finite), so the
existence part of the conclusion is true; the sanity section exhibits one full instance.
-/

namespace TuriMath.LesterTheorem.B

/-- Euclidean squared distance between two points of the plane `ℝ × ℝ`. -/
def sqDist (P Q : ℝ × ℝ) : ℝ := (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- Signed (doubled) area of the triangle `P Q R`: the cross product `(Q - P) × (R - P)`.
It is `0` iff `R` lies on line `PQ` (when `P ≠ Q`); its sign says on which side of line `PQ`
the point `R` lies. -/
def cross (P Q R : ℝ × ℝ) : ℝ := (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)

/-- Midpoint of the segment `PQ`. -/
noncomputable def midpt (P Q : ℝ × ℝ) : ℝ × ℝ := ((P.1 + Q.1) / 2, (P.2 + Q.2) / 2)

/-- **Lester's theorem.** In a scalene triangle `ABC`, the first and second Fermat points
`F₁ = X(13)`, `F₂ = X(14)`, the circumcenter `O` and the nine-point center `N` lie on one circle. -/
def Statement : Prop :=
  ∀ A B C A₁ B₁ A₂ B₂ O N : ℝ × ℝ,
    -- non-degenerate triangle
    cross A B C ≠ 0 →
    -- scalene
    sqDist A B ≠ sqDist B C → sqDist B C ≠ sqDist C A → sqDist C A ≠ sqDist A B →
    -- outward equilateral triangles on BC (apex A₁) and on CA (apex B₁)
    sqDist A₁ B = sqDist B C → sqDist A₁ C = sqDist B C → cross B C A₁ * cross B C A < 0 →
    sqDist B₁ C = sqDist C A → sqDist B₁ A = sqDist C A → cross C A B₁ * cross C A B < 0 →
    -- inward equilateral triangles on BC (apex A₂) and on CA (apex B₂)
    sqDist A₂ B = sqDist B C → sqDist A₂ C = sqDist B C → 0 < cross B C A₂ * cross B C A →
    sqDist B₂ C = sqDist C A → sqDist B₂ A = sqDist C A → 0 < cross C A B₂ * cross C A B →
    -- circumcenter
    sqDist O A = sqDist O B → sqDist O B = sqDist O C →
    -- nine-point center: centre of the circle through the side midpoints
    sqDist N (midpt B C) = sqDist N (midpt C A) → sqDist N (midpt C A) = sqDist N (midpt A B) →
    -- the two Fermat points exist (the two construction lines meet) ...
    ∃ F₁ F₂ : ℝ × ℝ,
      -- first Fermat point X(13): on lines A A₁ and B B₁
      cross A A₁ F₁ = 0 ∧ cross B B₁ F₁ = 0 ∧
      -- second Fermat point X(14): on lines A A₂ and B B₂
      cross A A₂ F₂ = 0 ∧ cross B B₂ F₂ = 0 ∧
      -- ... and F₁, F₂, O, N lie on one circle of positive radius
      ∃ P : ℝ × ℝ, ∃ ρ : ℝ, 0 < ρ ∧
        sqDist P F₁ = ρ ∧ sqDist P F₂ = ρ ∧ sqDist P O = ρ ∧ sqDist P N = ρ

/-! ## Sanity section

Concrete scalene triangle `A = (0,0)`, `B = (4,0)`, `C = (1,3)`
(squared sides `|AB|² = 16`, `|BC|² = 18`, `|CA|² = 10`).  With `s = √3`:
* outward apexes `A₁ = (5/2 + 3s/2, 3/2 + 3s/2)`, `B₁ = (1/2 - 3s/2, 3/2 + s/2)`;
* inward apexes  `A₂ = (5/2 - 3s/2, 3/2 - 3s/2)`, `B₂ = (1/2 + 3s/2, 3/2 - s/2)`;
* `F₁ = (10/13 + 4s/13, 24/13 - 6s/13)`, `F₂ = (10/13 - 4s/13, 24/13 + 6s/13)`;
* `O = (2, 1)`, `N = (3/2, 1)`;
* Lester circle: centre `(7/4, 5/2)`, squared radius `37/16`.
-/

section Sanity

/-- Concrete check: the triangle is non-degenerate and scalene (16, 18, 10). -/
example : cross (0, 0) (4, 0) (1, 3) ≠ 0 ∧
    sqDist (0, 0) (4, 0) = 16 ∧ sqDist (4, 0) (1, 3) = 18 ∧ sqDist (1, 3) (0, 0) = 10 := by
  norm_num [cross, sqDist]

/-- Concrete check: `(2,1)` is the circumcenter (squared circumradius 5). -/
example : sqDist (2, 1) (0, 0) = 5 ∧ sqDist (2, 1) (4, 0) = 5 ∧ sqDist (2, 1) (1, 3) = 5 := by
  norm_num [sqDist]

/-- Concrete check: `(3/2,1)` is the nine-point center (squared radius 5/4, a quarter of the
circumradius squared, as it should be). -/
example : sqDist (3/2, 1) (midpt (4, 0) (1, 3)) = 5/4 ∧ sqDist (3/2, 1) (midpt (1, 3) (0, 0)) = 5/4 ∧
    sqDist (3/2, 1) (midpt (0, 0) (4, 0)) = 5/4 := by
  norm_num [sqDist, midpt]

/-- All hypotheses of `Statement` hold at once (for the triangle above), and the conclusion holds
with witnesses `F₁`, `F₂` (the two Fermat points), centre `(7/4, 5/2)` and `ρ = 37/16`; so the
statement is neither vacuous nor false on this instance. -/
example :
    let s := Real.sqrt 3
    let A : ℝ × ℝ := (0, 0); let B : ℝ × ℝ := (4, 0); let C : ℝ × ℝ := (1, 3)
    let A₁ : ℝ × ℝ := (5/2 + 3*s/2, 3/2 + 3*s/2); let B₁ : ℝ × ℝ := (1/2 - 3*s/2, 3/2 + s/2)
    let A₂ : ℝ × ℝ := (5/2 - 3*s/2, 3/2 - 3*s/2); let B₂ : ℝ × ℝ := (1/2 + 3*s/2, 3/2 - s/2)
    let F₁ : ℝ × ℝ := (10/13 + 4*s/13, 24/13 - 6*s/13)
    let F₂ : ℝ × ℝ := (10/13 - 4*s/13, 24/13 + 6*s/13)
    let O : ℝ × ℝ := (2, 1); let N : ℝ × ℝ := (3/2, 1)
    (cross A B C ≠ 0 ∧
    sqDist A B ≠ sqDist B C ∧ sqDist B C ≠ sqDist C A ∧ sqDist C A ≠ sqDist A B ∧
    sqDist A₁ B = sqDist B C ∧ sqDist A₁ C = sqDist B C ∧ cross B C A₁ * cross B C A < 0 ∧
    sqDist B₁ C = sqDist C A ∧ sqDist B₁ A = sqDist C A ∧ cross C A B₁ * cross C A B < 0 ∧
    sqDist A₂ B = sqDist B C ∧ sqDist A₂ C = sqDist B C ∧ 0 < cross B C A₂ * cross B C A ∧
    sqDist B₂ C = sqDist C A ∧ sqDist B₂ A = sqDist C A ∧ 0 < cross C A B₂ * cross C A B ∧
    cross A A₁ F₁ = 0 ∧ cross B B₁ F₁ = 0 ∧
    cross A A₂ F₂ = 0 ∧ cross B B₂ F₂ = 0 ∧
    sqDist O A = sqDist O B ∧ sqDist O B = sqDist O C ∧
    sqDist N (midpt B C) = sqDist N (midpt C A) ∧ sqDist N (midpt C A) = sqDist N (midpt A B)) ∧
    (sqDist (7/4, 5/2) F₁ = 37/16 ∧ sqDist (7/4, 5/2) F₂ = 37/16 ∧
      sqDist (7/4, 5/2) O = 37/16 ∧ sqDist (7/4, 5/2) N = 37/16) := by
  intro s A B C A₁ B₁ A₂ B₂ F₁ F₂ O N
  have h2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : s ^ 3 = 3 * s := by rw [pow_succ, h2]
  have h4 : s ^ 4 = 9 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  have hlo : (1.732 : ℝ) < s := by
    rw [show s = Real.sqrt 3 from rfl, Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : s < 1.7321 := by
    rw [show s = Real.sqrt 3 from rfl, Real.sqrt_lt' (by norm_num)]; norm_num
  simp only [A, B, C, A₁, B₁, A₂, B₂, F₁, F₂, O, N, sqDist, cross, midpt]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> nlinarith [h2, h3, h4, hlo, hhi]

end Sanity

end TuriMath.LesterTheorem.B
