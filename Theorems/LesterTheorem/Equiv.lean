import Theorems.LesterTheorem.A
import Theorems.LesterTheorem.B

/-!
# Lester's theorem — equivalence of statements A and B (Euler)

`A.Statement` (Mathlib's Euclidean plane, `Affine.Triangle`, `circumcenter`, `ninePointCircle`,
`SOppSide`/`SSameSide`, lines as affine spans, "for every point on both construction lines") and
`B.Statement` (coordinates in `ℝ × ℝ`, cross products and squared distances, "there are points on
both construction lines") are matched as follows.

* Coordinates: `φ : Plane → ℝ × ℝ` and its inverse `ψ`; `dist² = sqDist`, line membership is
  `cross = 0`, strict opposite/same side of a line is a negative/positive product of crosses,
  affine independence of three points is `cross ≠ 0`.
* Circumcenter and nine-point center: both characterisations pin down the same point (a point
  equidistant from three non-collinear points is unique; the nine-point center of Mathlib is
  equidistant from the side midpoints).
* "∀ points on the two lines" vs "∃ points on the two lines": the two construction lines are
  never parallel (`nonpar`: their direction cross product is `-l·|AA₁|²` with `l = ±√3/2`),
  so the intersection point exists and is unique, and the two quantifier readings agree.

No direction proves Lester's theorem: each direction gets the circle from the other statement.
-/

namespace TuriMath.LesterTheorem.EquivAux
open EuclideanGeometry
open TuriMath.LesterTheorem.B (sqDist cross midpt)

abbrev Plane := TuriMath.LesterTheorem.A.Plane

def φ (p : Plane) : ℝ × ℝ := (p 0, p 1)
noncomputable def ψ (X : ℝ × ℝ) : Plane := !₂[X.1, X.2]

@[simp] lemma φ_ψ (X : ℝ × ℝ) : φ (ψ X) = X := by simp [φ, ψ]
@[simp] lemma ψ_φ (p : Plane) : ψ (φ p) = p := by
  ext i; fin_cases i <;> simp [φ, ψ]

lemma φ_inj {p q : Plane} : φ p = φ q ↔ p = q := ⟨fun h => by rw [← ψ_φ p, h, ψ_φ], fun h => h ▸ rfl⟩

lemma dist_sq (p q : Plane) : dist p q ^ 2 = sqDist (φ p) (φ q) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, sqDist, φ, Real.dist_eq, sq_abs]

lemma dist_eq_iff (p q r s : Plane) : dist p q = dist r s ↔ sqDist (φ p) (φ q) = sqDist (φ r) (φ s) := by
  rw [← dist_sq, ← dist_sq]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).symm

lemma vsub_apply (p q : Plane) (i : Fin 2) : (p -ᵥ q) i = p i - q i := rfl
lemma vadd_apply (v p : Plane) (i : Fin 2) : (v +ᵥ p) i = v i + p i := rfl
lemma smul_apply' (r : ℝ) (p : Plane) (i : Fin 2) : (r • p) i = r * p i := rfl

lemma mem_line_iff {p q x : Plane} (hpq : p ≠ q) :
    x ∈ line[ℝ, p, q] ↔ cross (φ p) (φ q) (φ x) = 0 := by
  have hx : x = (x -ᵥ p) +ᵥ p := (vsub_vadd x p).symm
  rw [hx, vadd_left_mem_affineSpan_pair, ← hx]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (· 0) hr
    have h1 := congrArg (· 1) hr
    simp only [smul_apply', vsub_apply] at h0 h1
    simp only [cross, φ]
    linear_combination -(q 0 - p 0) * h1 + (q 1 - p 1) * h0
  · intro h
    have hn : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := by
      intro h0
      apply hpq
      rw [← φ_inj]
      have : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
      have : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
      simp only [φ, Prod.mk.injEq]; constructor <;> linarith
    refine ⟨((x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1)) /
      ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2), ?_⟩
    simp only [cross, φ] at h
    ext i; fin_cases i <;> simp only [smul_apply', vsub_apply, div_mul_eq_mul_div] <;>
      rw [div_eq_iff hn] <;> simp only [Fin.zero_eta, Fin.mk_one]
    · linear_combination (q 1 - p 1) * h
    · linear_combination -(q 0 - p 0) * h

lemma φ_lineMap (r x : Plane) (t : ℝ) :
    φ (AffineMap.lineMap r x t) = (r 0 + t * (x 0 - r 0), r 1 + t * (x 1 - r 1)) := by
  simp only [AffineMap.lineMap_apply, φ, vadd_apply, smul_apply', vsub_apply]
  ext <;> simp <;> ring

lemma not_mem_line_iff {p q x : Plane} (hpq : p ≠ q) :
    x ∉ line[ℝ, p, q] ↔ cross (φ p) (φ q) (φ x) ≠ 0 := (mem_line_iff hpq).not

lemma sOppSide_iff {p q r x : Plane} (hpq : p ≠ q) :
    (line[ℝ, p, q]).SOppSide r x ↔ cross (φ p) (φ q) (φ r) * cross (φ p) (φ q) (φ x) < 0 := by
  constructor
  · intro h
    have hr := (not_mem_line_iff hpq).1 h.2.1
    have hx := (not_mem_line_iff hpq).1 h.2.2
    obtain ⟨m, hm, ⟨t, ⟨ht0, ht1⟩, rfl⟩⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.1 h.1
    rw [mem_line_iff hpq, φ_lineMap] at hm
    set cr := cross (φ p) (φ q) (φ r)
    set cx := cross (φ p) (φ q) (φ x)
    have e : cross (φ p) (φ q) (r 0 + t * (x 0 - r 0), r 1 + t * (x 1 - r 1))
        = (1 - t) * cr + t * cx := by simp only [cr, cx, cross, φ]; ring
    rw [e] at hm
    have hr2 := sq_pos_of_ne_zero hr
    by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · subst h1; apply hx; linear_combination hm
    · have h3 : cr * ((1 - t) * cr + t * cx) = 0 := by rw [hm, mul_zero]
      nlinarith [mul_nonneg ht0 hc, mul_pos (sub_pos.2 h1) hr2]
  · intro h
    set cr := cross (φ p) (φ q) (φ r)
    set cx := cross (φ p) (φ q) (φ x)
    have hr : cr ≠ 0 := by rintro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h
    have hx : cx ≠ 0 := by rintro h0; rw [h0, mul_zero] at h; exact lt_irrefl _ h
    have hd : cr - cx ≠ 0 := by
      intro h0; have e : cr = cx := by linarith
      rw [← e] at h; nlinarith [sq_nonneg cr]
    refine ⟨AffineSubspace.wOppSide_iff_exists_wbtw.2 ⟨AffineMap.lineMap r x (cr / (cr - cx)), ?_,
      ⟨cr / (cr - cx), ⟨?_, ?_⟩, rfl⟩⟩, (not_mem_line_iff hpq).2 hr, (not_mem_line_iff hpq).2 hx⟩
    · rw [mem_line_iff hpq, φ_lineMap]
      have e : cross (φ p) (φ q) (r 0 + cr / (cr - cx) * (x 0 - r 0), r 1 + cr / (cr - cx) * (x 1 - r 1))
          = cr + cr / (cr - cx) * (cx - cr) := by simp only [cr, cx, cross, φ]; ring
      rw [e]; field_simp; ring
    · rcases lt_or_gt_of_ne hr with h1 | h1
      · have : 0 < cx := by nlinarith
        exact div_nonneg_of_nonpos h1.le (by linarith)
      · have : cx < 0 := by nlinarith
        exact div_nonneg h1.le (by linarith)
    · rcases lt_or_gt_of_ne hr with h1 | h1
      · have : 0 < cx := by nlinarith
        rw [div_le_one_of_neg (by linarith)]; linarith
      · have : cx < 0 := by nlinarith
        rw [div_le_one (by linarith)]; linarith

lemma sSameSide_iff {p q r x : Plane} (hpq : p ≠ q) :
    (line[ℝ, p, q]).SSameSide r x ↔ 0 < cross (φ p) (φ q) (φ r) * cross (φ p) (φ q) (φ x) := by
  constructor
  · intro h
    have hr := (not_mem_line_iff hpq).1 h.2.1
    have hx := (not_mem_line_iff hpq).1 h.2.2
    rcases lt_or_gt_of_ne (mul_ne_zero hr hx) with h1 | h1
    · exact absurd h ((sOppSide_iff hpq).2 h1).not_sSameSide
    · exact h1
  · intro h
    set cr := cross (φ p) (φ q) (φ r)
    set cx := cross (φ p) (φ q) (φ x)
    have hr : cr ≠ 0 := by rintro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h
    have hx : cx ≠ 0 := by rintro h0; rw [h0, mul_zero] at h; exact lt_irrefl _ h
    rw [AffineSubspace.sSameSide_iff_exists_left (left_mem_affineSpan_pair ℝ p q)]
    refine ⟨(not_mem_line_iff hpq).2 hr, (not_mem_line_iff hpq).2 hx,
      (-(cx / cr)) • (r -ᵥ p) +ᵥ x, ?_, ?_⟩
    · rw [mem_line_iff hpq]
      have e : cross (φ p) (φ q) (φ ((-(cx / cr)) • (r -ᵥ p) +ᵥ x)) = cx - cx / cr * cr := by
        simp only [cr, cx, cross, φ, vadd_apply, smul_apply', vsub_apply]; ring
      rw [e]; field_simp; ring
    · rw [vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, neg_smul, neg_neg]
      exact SameRay.sameRay_pos_smul_right _ (by
        have : 0 < cx / cr := by
          rw [div_pos_iff]; rcases lt_or_gt_of_ne hr with h1 | h1
          · right; exact ⟨by nlinarith, h1⟩
          · left; exact ⟨by nlinarith, h1⟩
        exact this)


lemma affInd_iff (a b c : Plane) :
    AffineIndependent ℝ ![a, b, c] ↔ cross (φ a) (φ b) (φ c) ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set, not_iff_not]
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab; simp only [cross]; ring
    · exact (mem_line_iff hab).1 (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)
  · intro h
    by_cases hab : a = b
    · subst hab; simp [collinear_pair]
    · have := collinear_insert_of_mem_affineSpan_pair ((mem_line_iff hab).2 h)
      convert this using 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma tri_points (t : Affine.Triangle ℝ Plane) : ![t.points 0, t.points 1, t.points 2] = t.points := by
  funext i; fin_cases i <;> rfl

lemma tri_cross (t : Affine.Triangle ℝ Plane) :
    cross (φ (t.points 0)) (φ (t.points 1)) (φ (t.points 2)) ≠ 0 := by
  rw [← affInd_iff, tri_points]; exact t.independent

lemma centroid_apply (t : Affine.Triangle ℝ Plane) (i : Fin 2) :
    t.centroid i = (t.points 0 i + t.points 1 i + t.points 2 i) / 3 := by
  rw [Affine.Simplex.centroid, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _ (by simp)]
  simp [Fin.sum_univ_three, Finset.centroidWeights_apply]
  ring

lemma ninePoint_apply (t : Affine.Triangle ℝ Plane) (i : Fin 2) :
    t.ninePointCircle.center i = 3 / 2 * (t.centroid i - t.circumcenter i) + t.circumcenter i := by
  rw [Affine.Simplex.ninePointCircle_center]
  simp only [vadd_apply, smul_apply', vsub_apply]
  norm_num

lemma cross_cyc (A B C : ℝ × ℝ) : cross B C A = cross A B C := by simp only [cross]; ring
lemma cross_cyc2 (A B C : ℝ × ℝ) : cross C A B = cross A B C := by simp only [cross]; ring

lemma eq_of_equidist {A B C X Y : ℝ × ℝ} (h : cross A B C ≠ 0)
    (hX1 : sqDist X A = sqDist X B) (hX2 : sqDist X B = sqDist X C)
    (hY1 : sqDist Y A = sqDist Y B) (hY2 : sqDist Y B = sqDist Y C) : X = Y := by
  simp only [sqDist, cross] at *
  have e1 : (X.1 - Y.1) * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
    linear_combination (-(1/2:ℝ)) * (B.2 - C.2) * (hX1 - hY1) + (1/2:ℝ) * (A.2 - B.2) * (hX2 - hY2)
  have e2 : (X.2 - Y.2) * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
    linear_combination (1/2:ℝ) * (B.1 - C.1) * (hX1 - hY1) - (1/2:ℝ) * (A.1 - B.1) * (hX2 - hY2)
  have := (mul_eq_zero.1 e1).resolve_right h
  have := (mul_eq_zero.1 e2).resolve_right h
  ext <;> linarith

/-- The direction cross product of the lines `A A₁` and `B B₁`. -/
def dirCross (A A₁ B B₁ : ℝ × ℝ) : ℝ := (A₁.1 - A.1) * (B₁.2 - B.2) - (A₁.2 - A.2) * (B₁.1 - B.1)

lemma inter_unique {A A₁ B B₁ F F' : ℝ × ℝ} (hD : dirCross A A₁ B B₁ ≠ 0)
    (h1 : cross A A₁ F = 0) (h2 : cross B B₁ F = 0)
    (h1' : cross A A₁ F' = 0) (h2' : cross B B₁ F' = 0) : F = F' := by
  simp only [cross, dirCross] at *
  have e1 : (F.1 - F'.1) * ((A₁.1 - A.1) * (B₁.2 - B.2) - (A₁.2 - A.2) * (B₁.1 - B.1)) = 0 := by
    linear_combination (B₁.1 - B.1) * (h1 - h1') - (A₁.1 - A.1) * (h2 - h2')
  have e2 : (F.2 - F'.2) * ((A₁.1 - A.1) * (B₁.2 - B.2) - (A₁.2 - A.2) * (B₁.1 - B.1)) = 0 := by
    linear_combination (B₁.2 - B.2) * (h1 - h1') - (A₁.2 - A.2) * (h2 - h2')
  have := (mul_eq_zero.1 e1).resolve_right hD
  have := (mul_eq_zero.1 e2).resolve_right hD
  ext <;> linarith

lemma inter_exists {A A₁ B B₁ : ℝ × ℝ} (hD : dirCross A A₁ B B₁ ≠ 0) :
    ∃ F, cross A A₁ F = 0 ∧ cross B B₁ F = 0 := by
  set s := ((B₁.1 - B.1) * (A.2 - B.2) - (B₁.2 - B.2) * (A.1 - B.1)) / dirCross A A₁ B B₁
  refine ⟨(A.1 + s * (A₁.1 - A.1), A.2 + s * (A₁.2 - A.2)), ?_, ?_⟩
  · simp only [cross]; ring
  · simp only [cross, s]; field_simp; simp only [dirCross]; ring

lemma apex_form {P Q X : ℝ × ℝ} (hPQ : sqDist P Q ≠ 0)
    (h1 : sqDist X P = sqDist P Q) (h2 : sqDist X Q = sqDist P Q) :
    X.1 = (P.1 + Q.1) / 2 - cross P Q X / sqDist P Q * (Q.2 - P.2) ∧
    X.2 = (P.2 + Q.2) / 2 + cross P Q X / sqDist P Q * (Q.1 - P.1) ∧
    (cross P Q X / sqDist P Q) ^ 2 = 3 / 4 := by
  simp only [sqDist, cross] at *
  have hdw : (X.1 - (P.1 + Q.1) / 2) * (Q.1 - P.1) + (X.2 - (P.2 + Q.2) / 2) * (Q.2 - P.2) = 0 := by
    linear_combination (1/2:ℝ) * (h1 - h2)
  have hdd : (X.1 - (P.1 + Q.1) / 2) ^ 2 + (X.2 - (P.2 + Q.2) / 2) ^ 2
      = 3 / 4 * ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) := by
    linear_combination (1/2:ℝ) * (h1 + h2)
  refine ⟨?_, ?_, ?_⟩
  · have : ((Q.1 - P.1) * (X.2 - P.2) - (Q.2 - P.2) * (X.1 - P.1)) /
        ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) * (Q.2 - P.2) = -(X.1 - (P.1 + Q.1) / 2) := by
      rw [div_mul_eq_mul_div, div_eq_iff hPQ]; linear_combination (Q.1 - P.1) * hdw
    linarith
  · have : ((Q.1 - P.1) * (X.2 - P.2) - (Q.2 - P.2) * (X.1 - P.1)) /
        ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) * (Q.1 - P.1) = (X.2 - (P.2 + Q.2) / 2) := by
      rw [div_mul_eq_mul_div, div_eq_iff hPQ]; linear_combination -(Q.2 - P.2) * hdw
    linarith
  · rw [div_pow, div_eq_iff (pow_ne_zero 2 hPQ)]
    linear_combination ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) * hdd -
      ((X.1 - (P.1 + Q.1) / 2) * (Q.1 - P.1) + (X.2 - (P.2 + Q.2) / 2) * (Q.2 - P.2)) * hdw

lemma sqDist_pos_of_cross {A B C : ℝ × ℝ} (h : cross A B C ≠ 0) :
    0 < sqDist B C ∧ 0 < sqDist C A ∧ 0 < sqDist A B := by
  have key : ∀ P Q : ℝ × ℝ, sqDist P Q = 0 → P = Q := by
    intro P Q hPQ
    simp only [sqDist] at hPQ
    have : P.1 - Q.1 = 0 := by nlinarith [sq_nonneg (P.1 - Q.1), sq_nonneg (P.2 - Q.2)]
    have : P.2 - Q.2 = 0 := by nlinarith [sq_nonneg (P.1 - Q.1), sq_nonneg (P.2 - Q.2)]
    ext <;> linarith
  have nn : ∀ P Q : ℝ × ℝ, 0 ≤ sqDist P Q := fun P Q => by simp only [sqDist]; positivity
  refine ⟨lt_of_le_of_ne (nn _ _) fun e => h ?_, lt_of_le_of_ne (nn _ _) fun e => h ?_,
    lt_of_le_of_ne (nn _ _) fun e => h ?_⟩
  · rw [key _ _ e.symm]; simp only [cross]; ring
  · rw [key _ _ e.symm]; simp only [cross]; ring
  · rw [key _ _ e.symm]; simp only [cross]; ring

lemma nonpar {A B C X Y : ℝ × ℝ} (hABC : cross A B C ≠ 0)
    (hX1 : sqDist X B = sqDist B C) (hX2 : sqDist X C = sqDist B C)
    (hY1 : sqDist Y C = sqDist C A) (hY2 : sqDist Y A = sqDist C A)
    (hs : 0 < cross B C X * cross C A Y) (hXA : X ≠ A) : dirCross A X B Y ≠ 0 := by
  obtain ⟨hW1, hW2, -⟩ := sqDist_pos_of_cross hABC
  obtain ⟨x1, x2, hl⟩ := apex_form hW1.ne' hX1 hX2
  obtain ⟨y1, y2, hm⟩ := apex_form hW2.ne' hY1 hY2
  have hlm : 0 < cross B C X / sqDist B C * (cross C A Y / sqDist C A) := by
    rw [div_mul_div_comm]; exact div_pos hs (mul_pos hW1 hW2)
  generalize cross B C X / sqDist B C = l at x1 x2 hl hlm
  generalize cross C A Y / sqDist C A = m at y1 y2 hm hlm
  have hlm' : l = m := by
    have e : (l - m) * (l + m) = 0 := by linear_combination hl - hm
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · exfalso; have : m = -l := by linarith
      subst this; nlinarith [sq_nonneg l]
  subst hlm'
  have hl0 : l ≠ 0 := by rintro rfl; simp at hlm
  have hn : (X.1 - A.1) ^ 2 + (X.2 - A.2) ^ 2 ≠ 0 := by
    intro h0; apply hXA
    have : X.1 - A.1 = 0 := by nlinarith [sq_nonneg (X.1 - A.1), sq_nonneg (X.2 - A.2)]
    have : X.2 - A.2 = 0 := by nlinarith [sq_nonneg (X.1 - A.1), sq_nonneg (X.2 - A.2)]
    ext <;> linarith
  have e : dirCross A X B Y = -l * ((X.1 - A.1) ^ 2 + (X.2 - A.2) ^ 2) := by
    simp only [dirCross]; rw [x1, x2, y1, y2]
    linear_combination (-A.1 * B.2 + A.1 * C.2 + A.2 * B.1 - A.2 * C.1 + B.1 ^ 2 * l
      - 2 * B.1 * C.1 * l - B.1 * C.2 + B.2 ^ 2 * l + B.2 * C.1 - 2 * B.2 * C.2 * l
      + C.1 ^ 2 * l + C.2 ^ 2 * l) * hl
  rw [e]; exact mul_ne_zero (neg_ne_zero.2 hl0) hn

lemma sqDist_comm (P Q : ℝ × ℝ) : sqDist P Q = sqDist Q P := by simp only [sqDist]; ring

lemma mem_sphere_of {x : Plane} {P : ℝ × ℝ} {ρ : ℝ} (h : sqDist P (φ x) = ρ) :
    x ∈ (⟨ψ P, √ρ⟩ : Sphere Plane) := by
  rw [EuclideanGeometry.mem_sphere]
  show dist x (ψ P) = √ρ
  rw [← h, sqDist_comm, show sqDist (φ x) P = sqDist (φ x) (φ (ψ P)) by rw [φ_ψ], ← dist_sq,
    Real.sqrt_sq dist_nonneg]

lemma sqDist_of_mem {x : Plane} {s : Sphere Plane} (h : x ∈ s) :
    sqDist (φ s.center) (φ x) = s.radius ^ 2 := by
  rw [EuclideanGeometry.mem_sphere] at h
  rw [sqDist_comm, ← dist_sq, h]

lemma circ_eq (t : Affine.Triangle ℝ Plane) :
    sqDist (φ t.circumcenter) (φ (t.points 0)) = sqDist (φ t.circumcenter) (φ (t.points 1)) ∧
    sqDist (φ t.circumcenter) (φ (t.points 1)) = sqDist (φ t.circumcenter) (φ (t.points 2)) := by
  refine ⟨(dist_eq_iff _ _ _ _).1 ?_, (dist_eq_iff _ _ _ _).1 ?_⟩ <;>
    rw [dist_comm, t.dist_circumcenter_eq_circumradius, dist_comm,
      t.dist_circumcenter_eq_circumradius]

lemma nine_eq (t : Affine.Triangle ℝ Plane) :
    let A := φ (t.points 0); let B := φ (t.points 1); let C := φ (t.points 2)
    let N := φ t.ninePointCircle.center
    sqDist N (midpt B C) = sqDist N (midpt C A) ∧ sqDist N (midpt C A) = sqDist N (midpt A B) := by
  obtain ⟨h1, h2⟩ := circ_eq t
  simp only [sqDist, midpt, φ, ninePoint_apply, centroid_apply] at h1 h2 ⊢
  constructor
  · linear_combination (1/4:ℝ) * h1
  · linear_combination (1/4:ℝ) * h2

lemma midpt_cross (A B C : ℝ × ℝ) :
    cross (midpt B C) (midpt C A) (midpt A B) = cross A B C / 4 := by
  simp only [cross, midpt]; ring

lemma ne_of_cross {A B C : ℝ × ℝ} (h : cross A B C ≠ 0) : A ≠ B ∧ B ≠ C ∧ C ≠ A := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;> simp only [cross] <;> ring

lemma ne_of_φ {p q : Plane} (h : φ p ≠ φ q) : p ≠ q := fun e => h (e ▸ rfl)

lemma pos_of_two_neg {x y σ : ℝ} (hx : x * σ < 0) (hy : y * σ < 0) : 0 < x * y := by
  have h := mul_pos_of_neg_of_neg hx hy
  have hσ : σ ≠ 0 := by rintro rfl; simp at hx
  rw [show x * σ * (y * σ) = (x * y) * (σ * σ) by ring] at h
  exact (pos_iff_pos_of_mul_pos h).2 (mul_self_pos.2 hσ)

lemma pos_of_two_pos {x y σ : ℝ} (hx : 0 < x * σ) (hy : 0 < y * σ) : 0 < x * y := by
  have h := mul_pos hx hy
  have hσ : σ ≠ 0 := by rintro rfl; simp at hx
  rw [show x * σ * (y * σ) = (x * y) * (σ * σ) by ring] at h
  exact (pos_iff_pos_of_mul_pos h).2 (mul_self_pos.2 hσ)

end TuriMath.LesterTheorem.EquivAux

namespace TuriMath.LesterTheorem

open EuclideanGeometry EquivAux
open TuriMath.LesterTheorem.B (sqDist cross midpt)

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · -- A → B
    intro hA A B C A₁ B₁ A₂ B₂ O N hc h1 h2 h3 hA1a hA1b hA1s hB1a hB1b hB1s
      hA2a hA2b hA2s hB2a hB2b hB2s hO1 hO2 hN1 hN2
    have hind : AffineIndependent ℝ ![ψ A, ψ B, ψ C] := (affInd_iff _ _ _).2 (by simpa using hc)
    let t : Affine.Triangle ℝ Plane := ⟨![ψ A, ψ B, ψ C], hind⟩
    have t0 : t.points 0 = ψ A := rfl
    have t1 : t.points 1 = ψ B := rfl
    have t2 : t.points 2 = ψ C := rfl
    obtain ⟨hAB, hBC, hCA⟩ := ne_of_cross hc
    have hσ1 : cross B C A = cross A B C := cross_cyc A B C
    have hσ2 : cross C A B = cross A B C := cross_cyc2 A B C
    -- the construction lines are not parallel
    have hA1A : A₁ ≠ A := by
      rintro rfl; nlinarith [mul_self_nonneg (cross B C A₁)]
    have hA2A : A₂ ≠ A := by rintro rfl; exact h1 hA2a
    have hB1B : B₁ ≠ B := by
      rintro rfl; nlinarith [mul_self_nonneg (cross C A B₁)]
    have hB2B : B₂ ≠ B := by rintro rfl; exact h2 hB2a
    have hD1 := nonpar hc hA1a hA1b hB1a hB1b
      (pos_of_two_neg (σ := cross A B C) (by rwa [← hσ1]) (by rwa [← hσ2])) hA1A
    have hD2 := nonpar hc hA2a hA2b hB2a hB2b
      (pos_of_two_pos (σ := cross A B C) (by rwa [← hσ1]) (by rwa [← hσ2])) hA2A
    obtain ⟨F₁, hF1a, hF1b⟩ := inter_exists hD1
    obtain ⟨F₂, hF2a, hF2b⟩ := inter_exists hD2
    refine ⟨F₁, F₂, hF1a, hF1b, hF2a, hF2b, ?_⟩
    -- feed A
    have hbc : ψ B ≠ ψ C := ne_of_φ (by simpa using hBC)
    have hca : ψ C ≠ ψ A := ne_of_φ (by simpa using hCA)
    have hA := hA t
    simp only [t0, t1, t2] at hA
    obtain ⟨s, hs, m1, m2, mN, mO⟩ := hA
      (by rw [Ne, dist_eq_iff]; simpa using h1) (by rw [Ne, dist_eq_iff]; simpa using h2)
      (by rw [Ne, dist_eq_iff]; simpa using h3) (ψ F₁) (ψ F₂)
      ⟨ψ A₁, ψ B₁, ⟨by rw [dist_eq_iff]; simpa using hA1a, by rw [dist_eq_iff]; simpa using hA1b,
          by rw [sOppSide_iff hbc]; simpa [mul_comm] using hA1s⟩,
        ⟨by rw [dist_eq_iff]; simpa using hB1a, by rw [dist_eq_iff]; simpa using hB1b,
          by rw [sOppSide_iff hca]; simpa [mul_comm] using hB1s⟩,
        by rw [mem_line_iff (ne_of_φ (by simpa using hA1A.symm))]; simpa using hF1a,
        by rw [mem_line_iff (ne_of_φ (by simpa using hB1B.symm))]; simpa using hF1b⟩
      ⟨ψ A₂, ψ B₂, ⟨by rw [dist_eq_iff]; simpa using hA2a, by rw [dist_eq_iff]; simpa using hA2b,
          by rw [sSameSide_iff hbc]; simpa [mul_comm] using hA2s⟩,
        ⟨by rw [dist_eq_iff]; simpa using hB2a, by rw [dist_eq_iff]; simpa using hB2b,
          by rw [sSameSide_iff hca]; simpa [mul_comm] using hB2s⟩,
        by rw [mem_line_iff (ne_of_φ (by simpa using hA2A.symm))]; simpa using hF2a,
        by rw [mem_line_iff (ne_of_φ (by simpa using hB2B.symm))]; simpa using hF2b⟩
    -- the circumcenter and nine-point center are O and N
    have hO : φ t.circumcenter = O := by
      obtain ⟨e1, e2⟩ := circ_eq t
      simp only [t0, t1, t2, φ_ψ] at e1 e2
      exact eq_of_equidist hc e1 e2 hO1 hO2
    have hN : φ t.ninePointCircle.center = N := by
      obtain ⟨e1, e2⟩ := nine_eq t
      simp only [t0, t1, t2, φ_ψ] at e1 e2
      have hm : cross (midpt B C) (midpt C A) (midpt A B) ≠ 0 := by
        rw [midpt_cross]; exact div_ne_zero hc four_ne_zero
      exact eq_of_equidist hm e1 e2 hN1 hN2
    refine ⟨φ s.center, s.radius ^ 2, by positivity, ?_, ?_, ?_, ?_⟩
    · simpa using sqDist_of_mem m1
    · simpa using sqDist_of_mem m2
    · rw [← hO]; exact sqDist_of_mem mO
    · rw [← hN]; exact sqDist_of_mem mN
  · -- B → A
    intro hB t
    dsimp only
    intro h1 h2 h3 f₁ f₂ ⟨a₁, b₁, ha₁, hb₁, hf1a, hf1b⟩ ⟨a₂, b₂, ha₂, hb₂, hf2a, hf2b⟩
    have hc := tri_cross t
    set a := t.points 0
    set b := t.points 1
    set c := t.points 2
    obtain ⟨hAB, hBC, hCA⟩ := ne_of_cross hc
    have hbc : b ≠ c := ne_of_φ hBC
    have hca : c ≠ a := ne_of_φ hCA
    have hσ1 : cross (φ b) (φ c) (φ a) = cross (φ a) (φ b) (φ c) := cross_cyc _ _ _
    have hσ2 : cross (φ c) (φ a) (φ b) = cross (φ a) (φ b) (φ c) := cross_cyc2 _ _ _
    have sA1 := (sOppSide_iff hbc).1 ha₁.2.2
    have sB1 := (sOppSide_iff hca).1 hb₁.2.2
    have sA2 := (sSameSide_iff hbc).1 ha₂.2.2
    have sB2 := (sSameSide_iff hca).1 hb₂.2.2
    have dA1a := (dist_eq_iff _ _ _ _).1 ha₁.1
    have dA1b := (dist_eq_iff _ _ _ _).1 ha₁.2.1
    have dB1a := (dist_eq_iff _ _ _ _).1 hb₁.1
    have dB1b := (dist_eq_iff _ _ _ _).1 hb₁.2.1
    have dA2a := (dist_eq_iff _ _ _ _).1 ha₂.1
    have dA2b := (dist_eq_iff _ _ _ _).1 ha₂.2.1
    have dB2a := (dist_eq_iff _ _ _ _).1 hb₂.1
    have dB2b := (dist_eq_iff _ _ _ _).1 hb₂.2.1
    have s1 : ¬ sqDist (φ a) (φ b) = sqDist (φ b) (φ c) := by rw [← dist_eq_iff]; exact h1
    have s2 : ¬ sqDist (φ b) (φ c) = sqDist (φ c) (φ a) := by rw [← dist_eq_iff]; exact h2
    have s3 : ¬ sqDist (φ c) (φ a) = sqDist (φ a) (φ b) := by rw [← dist_eq_iff]; exact h3
    have hA1A : φ a₁ ≠ φ a := by
      intro e; rw [e] at sA1; nlinarith [mul_self_nonneg (cross (φ b) (φ c) (φ a))]
    have hB1B : φ b₁ ≠ φ b := by
      intro e; rw [e] at sB1; nlinarith [mul_self_nonneg (cross (φ c) (φ a) (φ b))]
    have hA2A : φ a₂ ≠ φ a := by intro e; rw [e] at dA2a; exact s1 dA2a
    have hB2B : φ b₂ ≠ φ b := by intro e; rw [e] at dB2a; exact s2 dB2a
    have hD1 := nonpar hc dA1a dA1b dB1a dB1b
      (pos_of_two_neg (σ := cross (φ a) (φ b) (φ c)) (by rw [← hσ1, mul_comm]; exact sA1)
        (by rw [← hσ2, mul_comm]; exact sB1)) hA1A
    have hD2 := nonpar hc dA2a dA2b dB2a dB2b
      (pos_of_two_pos (σ := cross (φ a) (φ b) (φ c)) (by rw [← hσ1, mul_comm]; exact sA2)
        (by rw [← hσ2, mul_comm]; exact sB2)) hA2A
    have l1a := (mem_line_iff (ne_of_φ hA1A.symm)).1 hf1a
    have l1b := (mem_line_iff (ne_of_φ hB1B.symm)).1 hf1b
    have l2a := (mem_line_iff (ne_of_φ hA2A.symm)).1 hf2a
    have l2b := (mem_line_iff (ne_of_φ hB2B.symm)).1 hf2b
    obtain ⟨O1, O2⟩ := circ_eq t
    obtain ⟨N1, N2⟩ := nine_eq t
    obtain ⟨F₁, F₂, hF1a, hF1b, hF2a, hF2b, P, ρ, hρ, hP1, hP2, hPO, hPN⟩ :=
      hB (φ a) (φ b) (φ c) (φ a₁) (φ b₁) (φ a₂) (φ b₂) (φ t.circumcenter)
        (φ t.ninePointCircle.center) hc s1 s2 s3 dA1a dA1b (by rw [mul_comm]; exact sA1)
        dB1a dB1b (by rw [mul_comm]; exact sB1) dA2a dA2b (by rw [mul_comm]; exact sA2)
        dB2a dB2b (by rw [mul_comm]; exact sB2) O1 O2 N1 N2
    have e1 : φ f₁ = F₁ := inter_unique hD1 l1a l1b hF1a hF1b
    have e2 : φ f₂ = F₂ := inter_unique hD2 l2a l2b hF2a hF2b
    refine ⟨⟨ψ P, √ρ⟩, Real.sqrt_pos.2 hρ, mem_sphere_of (by rw [e1]; exact hP1),
      mem_sphere_of (by rw [e2]; exact hP2), mem_sphere_of hPN, mem_sphere_of hPO⟩

end TuriMath.LesterTheorem
