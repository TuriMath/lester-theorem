import Theorems.LesterTheorem.Equiv

/-!
# Lester's theorem: proof of statement A (Euler)

Strategy: prove statement B (coordinates in `ℝ × ℝ`) and transfer it to A through the proven
equivalence `equiv`.  For B, a similarity sends the triangle to `(0,0), (1,0), (p,q)`; there the
two Fermat points, the circumcenter, the nine-point center and the Lester circle centre are explicit
rational functions of `p, q` and `l = ±√3/2` (`l^2 = 3/4`), and the claims are polynomial identities.
No Mathlib statement of Lester's theorem or of the Fermat point is used.
-/
set_option maxRecDepth 100000
namespace TuriMath.LesterTheorem.Core
open TuriMath.LesterTheorem.B (sqDist cross midpt)

noncomputable def Qd (p q : ℝ) : ℝ := p^4-2*p^3+2*p^2*q^2+3*p^2-2*p*q^2-2*p+q^4-q^2+1
noncomputable def Fn (p q l : ℝ) : ℝ × ℝ :=
  ((-8*l*p^3*q + 12*l*p^2*q - 8*l*p*q^3 + 4*l*q^3 - 2*l*q + 3*p^4 + 6*p^2*q^2 - 12*p*q^2 + 3*p + 3*q^4) / (6*Qd p q),
   (6*l*p^4 - 12*l*p^3 + 4*l*p^2*q^2 + 12*l*p^2 - 4*l*p*q^2 - 6*l*p - 2*l*q^4 + 4*l*q^2 + 12*p^2*q - 12*p*q + 3*q) / (6*Qd p q))
noncomputable def A1n (p q l : ℝ) : ℝ × ℝ := ((1+p)/2 - l*q, q/2 + l*(p-1))
noncomputable def B1n (p q l : ℝ) : ℝ × ℝ := (p/2 + l*q, q/2 - l*p)

lemma Qd_ne (p q l : ℝ) (hl : l^2 = 3/4) (h1 : 2*p-1 ≠ 0) : Qd p q ≠ 0 := by
  have e : Qd p q = (p^2-p+q^2+1 - 2*l*q) * (p^2-p+q^2+1 + 2*l*q) := by
    unfold Qd; linear_combination (4*q^2) * hl
  have hp : p - 1/2 ≠ 0 := fun h => h1 (by linarith)
  have hp2 := sq_pos_of_ne_zero hp
  rw [e]; apply mul_ne_zero <;> nlinarith [sq_nonneg (q - l), sq_nonneg (q + l)]

lemma line1 (p q l : ℝ) (hl : l^2 = 3/4) (hQ : Qd p q ≠ 0) :
    cross (0,0) (A1n p q l) (Fn p q l) = 0 := by
  unfold cross A1n Fn; simp only
  field_simp
  unfold Qd
  ring_nf
  have h3 : l^3 = 3/4*l := by rw [pow_succ, hl]
  have h4 : l^4 = 9/16 := by rw [show l^4 = (l^2)^2 by ring, hl]; norm_num
  simp only [hl, h3, h4]
  ring

lemma line2 (p q l : ℝ) (hl : l^2 = 3/4) (hQ : Qd p q ≠ 0) :
    cross (1,0) (B1n p q l) (Fn p q l) = 0 := by
  unfold cross B1n Fn; simp only
  field_simp
  unfold Qd
  ring_nf
  have h3 : l^3 = 3/4*l := by rw [pow_succ, hl]
  have h4 : l^4 = 9/16 := by rw [show l^4 = (l^2)^2 by ring, hl]; norm_num
  simp only [hl, h3, h4]
  ring

noncomputable def Kd (p q : ℝ) : ℝ := 24*q^2*(2*p - 1)*(p^2 - 2*p + q^2)*(p^2 + q^2 - 1)
noncomputable def Pa (p q : ℝ) : ℝ := 9*p^8 - 36*p^7 + 24*p^6*q^2 + 63*p^6 - 48*p^5*q^2 - 63*p^5 + 18*p^4*q^4 - 15*p^4*q^2 + 36*p^4 + 12*p^3*q^4 + 30*p^3*q^2 - 9*p^3 - 51*p^2*q^4 + 18*p^2*q^2 + 24*p*q^6 - 3*p*q^4 - 9*p*q^2 - 3*q^8 - 5*q^6 + 6*q^4
noncomputable def Pb (p q : ℝ) : ℝ := 12*p^7*q - 42*p^6*q + 36*p^5*q^3 + 48*p^5*q - 90*p^4*q^3 - 15*p^4*q + 36*p^3*q^5 + 24*p^3*q^3 - 6*p^3*q - 54*p^2*q^5 + 54*p^2*q^3 + 3*p^2*q + 12*p*q^7 + 8*p*q^5 - 30*p*q^3 - 6*q^7 + 5*q^5 + 3*q^3
noncomputable def On (p q : ℝ) : ℝ × ℝ := (q/(2*q), (p^2+q^2-p)/(2*q))
noncomputable def Nn (p q : ℝ) : ℝ × ℝ := ((2*p+1)*q/(4*q), (q^2-p^2+p)/(4*q))
noncomputable def Pn (p q : ℝ) : ℝ × ℝ := (Pa p q / Kd p q, Pb p q / Kd p q)

lemma gen {a b c d e f K M R : ℝ} (hK : K ≠ 0) (hM : M ≠ 0) (hR : R ≠ 0)
    (h : ((a*M-c*K)^2+(b*M-d*K)^2)*R^2 = ((a*R-e*K)^2+(b*R-f*K)^2)*M^2) :
    sqDist (a/K, b/K) (c/M, d/M) = sqDist (a/K, b/K) (e/R, f/R) := by
  unfold sqDist; simp only
  field_simp
  linear_combination h

set_option maxHeartbeats 4000000 in
lemma circF (p q l : ℝ) (hl : l^2 = 3/4) (hQ : Qd p q ≠ 0) (hq : q ≠ 0) (h1 : 2*p-1 ≠ 0)
    (h2 : p^2-2*p+q^2 ≠ 0) (h3 : p^2+q^2-1 ≠ 0) :
    sqDist (Pn p q) (Fn p q l) = sqDist (Pn p q) (On p q) := by
  have hK : Kd p q ≠ 0 := by unfold Kd; positivity
  exact gen hK (by positivity) (by positivity) (by
    unfold Pa Pb Kd Qd; linear_combination (331776*p^18*q^6 - 2985984*p^17*q^6 + 2359296*p^16*q^8 + 11363328*p^16*q^6 - 18874368*p^15*q^8 - 23224320*p^15*q^6 + 7225344*p^14*q^10 + 62300160*p^14*q^8 + 24385536*p^14*q^6 - 50577408*p^13*q^10 - 105799680*p^13*q^8 - 1161216*p^13*q^6 + 12386304*p^12*q^12 + 141668352*p^12*q^10 + 83920896*p^12*q^8 - 36080640*p^12*q^6 - 74317824*p^11*q^12 - 192503808*p^11*q^10 + 13086720*p^11*q^8 + 54743040*p^11*q^6 + 12902400*p^10*q^14 + 171565056*p^10*q^12 + 102758400*p^10*q^10 - 100472832*p^10*q^8 - 36080640*p^10*q^6 - 64512000*p^9*q^14 - 176578560*p^9*q^12 + 45398016*p^9*q^10 + 110039040*p^9*q^8 - 1161216*p^9*q^6 + 8257536*p^8*q^16 + 117872640*p^8*q^14 + 47720448*p^8*q^12 - 96519168*p^8*q^10 - 64392192*p^8*q^8 + 24385536*p^8*q^6 - 33030144*p^7*q^16 - 84418560*p^7*q^14 + 51093504*p^7*q^12 + 62595072*p^7*q^10 + 15409152*p^7*q^8 - 23224320*p^7*q^6 + 3096576*p^6*q^18 + 45047808*p^6*q^16 + 18432*p^6*q^14 - 35721216*p^6*q^12 - 32126976*p^6*q^10 + 10764288*p^6*q^8 + 11363328*p^6*q^6 - 9289728*p^5*q^18 - 19537920*p^5*q^16 + 24459264*p^5*q^14 + 4202496*p^5*q^12 + 15740928*p^5*q^10 - 12902400*p^5*q^8 - 2985984*p^5*q^6 + 589824*p^4*q^20 + 8663040*p^4*q^18 - 5400576*p^4*q^16 - 3363840*p^4*q^14 - 3594240*p^4*q^12 - 2691072*p^4*q^10 + 5483520*p^4*q^8 + 331776*p^4*q^6 - 1179648*p^3*q^20 - 1843200*p^3*q^18 + 4829184*p^3*q^16 - 3502080*p^3*q^14 + 4202496*p^3*q^12 - 1548288*p^3*q^10 - 958464*p^3*q^8 + 36864*p^2*q^22 + 663552*p^2*q^20 - 940032*p^2*q^18 + 239616*p^2*q^16 + 230400*p^2*q^14 - 884736*p^2*q^12 + 617472*p^2*q^10 + 36864*p^2*q^8 - 36864*p*q^22 - 73728*p*q^20 + 313344*p*q^18 - 405504*p*q^16 + 313344*p*q^14 - 73728*p*q^12 - 36864*p*q^10 + 9216*q^22 - 18432*q^20 + 9216*q^18 + 9216*q^16 - 18432*q^14 + 9216*q^12) * hl)

set_option maxHeartbeats 4000000 in
lemma circN (p q : ℝ) (hq : q ≠ 0) (h1 : 2*p-1 ≠ 0)
    (h2 : p^2-2*p+q^2 ≠ 0) (h3 : p^2+q^2-1 ≠ 0) :
    sqDist (Pn p q) (Nn p q) = sqDist (Pn p q) (On p q) := by
  have hK : Kd p q ≠ 0 := by unfold Kd; positivity
  exact gen hK (by positivity) (by positivity) (by
    unfold Pa Pb Kd; ring)

lemma core (p q l : ℝ) (hl : l^2 = 3/4) (hq : q ≠ 0) (h1 : 2*p-1 ≠ 0)
    (h2 : p^2-2*p+q^2 ≠ 0) (h3 : p^2+q^2-1 ≠ 0) :
    cross (0,0) (A1n p q l) (Fn p q l) = 0 ∧ cross (1,0) (B1n p q l) (Fn p q l) = 0 ∧
    cross (0,0) (A1n p q (-l)) (Fn p q (-l)) = 0 ∧ cross (1,0) (B1n p q (-l)) (Fn p q (-l)) = 0 ∧
    sqDist (Pn p q) (Fn p q l) = sqDist (Pn p q) (On p q) ∧
    sqDist (Pn p q) (Fn p q (-l)) = sqDist (Pn p q) (On p q) ∧
    sqDist (Pn p q) (Nn p q) = sqDist (Pn p q) (On p q) ∧
    0 < sqDist (Pn p q) (On p q) := by
  have hl' : (-l)^2 = 3/4 := by rw [neg_sq]; exact hl
  have hQ := Qd_ne p q l hl h1
  have hQ' := Qd_ne p q (-l) hl' h1
  refine ⟨line1 p q l hl hQ, line2 p q l hl hQ, line1 p q (-l) hl' hQ', line2 p q (-l) hl' hQ',
    circF p q l hl hQ hq h1 h2 h3, circF p q (-l) hl' hQ' hq h1 h2 h3, circN p q hq h1 h2 h3, ?_⟩
  have hN := circN p q hq h1 h2 h3
  have nn : ∀ X Y : ℝ × ℝ, 0 ≤ sqDist X Y := fun X Y => by unfold sqDist; positivity
  refine lt_of_le_of_ne (nn _ _) (fun h0 => ?_)
  have hO0 : (Pn p q).1 - (On p q).1 = 0 ∧ (Pn p q).2 - (On p q).2 = 0 := by
    unfold sqDist at h0; constructor <;> nlinarith [sq_nonneg ((Pn p q).1 - (On p q).1), sq_nonneg ((Pn p q).2 - (On p q).2)]
  have hN0 : (Pn p q).1 - (Nn p q).1 = 0 := by
    rw [← h0] at hN; unfold sqDist at hN; nlinarith [sq_nonneg ((Pn p q).1 - (Nn p q).1), sq_nonneg ((Pn p q).2 - (Nn p q).2)]
  have : (On p q).1 = (Nn p q).1 := by linarith [hO0.1]
  apply h1
  unfold On Nn at this; simp only at this
  field_simp at this
  linarith

/-! ### Transport from the normalized triangle `A=(0,0)`, `B=(1,0)`, `C=(p,q)` -/

/-- The similarity (rotation-scaling and translation) sending `(0,0) ↦ A`, `(1,0) ↦ B`. -/
noncomputable def Phi (A B u : ℝ × ℝ) : ℝ × ℝ :=
  (A.1 + u.1 * (B.1 - A.1) - u.2 * (B.2 - A.2), A.2 + u.1 * (B.2 - A.2) + u.2 * (B.1 - A.1))

noncomputable def apx (P Q : ℝ × ℝ) (l : ℝ) : ℝ × ℝ :=
  ((P.1 + Q.1) / 2 - l * (Q.2 - P.2), (P.2 + Q.2) / 2 + l * (Q.1 - P.1))

lemma Phi_zero (A B : ℝ × ℝ) : Phi A B (0, 0) = A := by simp [Phi]
lemma Phi_one (A B : ℝ × ℝ) : Phi A B (1, 0) = B := by simp [Phi]
lemma sqDist_Phi (A B u v : ℝ × ℝ) :
    sqDist (Phi A B u) (Phi A B v) = sqDist A B * sqDist u v := by
  unfold sqDist Phi; simp only; ring
lemma cross_Phi (A B u v x : ℝ × ℝ) :
    cross (Phi A B u) (Phi A B v) (Phi A B x) = sqDist A B * cross u v x := by
  unfold cross sqDist Phi; simp only; ring
lemma midpt_Phi (A B u v : ℝ × ℝ) :
    midpt (Phi A B u) (Phi A B v) = Phi A B (midpt u v) := by
  unfold midpt Phi; ext <;> simp only <;> ring
lemma Phi_apx (A B u v : ℝ × ℝ) (l : ℝ) :
    Phi A B (apx u v l) = apx (Phi A B u) (Phi A B v) l := by
  unfold apx Phi; ext <;> simp only <;> ring

lemma A1n_eq (p q l : ℝ) : A1n p q l = apx (1, 0) (p, q) l := by
  unfold A1n apx; ext <;> simp only <;> ring
lemma B1n_eq (p q l : ℝ) : B1n p q l = apx (p, q) (0, 0) l := by
  unfold B1n apx; ext <;> simp only <;> ring

lemma apex_eq {P Q X : ℝ × ℝ} (hPQ : sqDist P Q ≠ 0)
    (h1 : sqDist X P = sqDist P Q) (h2 : sqDist X Q = sqDist P Q) :
    X = apx P Q (cross P Q X / sqDist P Q) ∧ (cross P Q X / sqDist P Q) ^ 2 = 3 / 4 := by
  obtain ⟨a, b, c⟩ := TuriMath.LesterTheorem.EquivAux.apex_form hPQ h1 h2
  refine ⟨?_, c⟩
  unfold apx; ext
  · simp only; linarith
  · simp only; linarith

lemma On_d1 (p q : ℝ) (hq : q ≠ 0) : sqDist (On p q) (0,0) = sqDist (On p q) (1,0) := by
  unfold sqDist On; simp only; field_simp; ring
lemma On_d2 (p q : ℝ) (hq : q ≠ 0) : sqDist (On p q) (1,0) = sqDist (On p q) (p,q) := by
  unfold sqDist On; simp only; field_simp; ring
lemma Nn_d1 (p q : ℝ) (hq : q ≠ 0) :
    sqDist (Nn p q) (midpt (1,0) (p,q)) = sqDist (Nn p q) (midpt (p,q) (0,0)) := by
  unfold sqDist Nn midpt; simp only; field_simp; ring
lemma Nn_d2 (p q : ℝ) (hq : q ≠ 0) :
    sqDist (Nn p q) (midpt (p,q) (0,0)) = sqDist (Nn p q) (midpt (0,0) (1,0)) := by
  unfold sqDist Nn midpt; simp only; field_simp; ring

theorem B_true : B.Statement := by
  unfold B.Statement
  intro A B C A₁ B₁ A₂ B₂ O N hc h1 h2 h3 hA1a hA1b hA1s hB1a hB1b hB1s hA2a hA2b hA2s hB2a hB2b hB2s
    hO1 hO2 hN1 hN2
  obtain ⟨hBC, hCA, hAB⟩ := TuriMath.LesterTheorem.EquivAux.sqDist_pos_of_cross hc
  have hσ1 : cross B C A = cross A B C := TuriMath.LesterTheorem.EquivAux.cross_cyc A B C
  have hσ2 : cross C A B = cross A B C := TuriMath.LesterTheorem.EquivAux.cross_cyc2 A B C
  obtain ⟨eA1, lA2⟩ := apex_eq hBC.ne' hA1a hA1b
  obtain ⟨eB1, lB2⟩ := apex_eq hCA.ne' hB1a hB1b
  obtain ⟨eA2, lC2⟩ := apex_eq hBC.ne' hA2a hA2b
  obtain ⟨eB2, lD2⟩ := apex_eq hCA.ne' hB2a hB2b
  set σ := cross A B C with hσ
  set lA := cross B C A₁ / sqDist B C with hlA
  set lB := cross C A B₁ / sqDist C A with hlB
  set lC := cross B C A₂ / sqDist B C with hlC
  set lD := cross C A B₂ / sqDist C A with hlD
  have sA : lA * σ < 0 := by
    rw [hlA, div_mul_eq_mul_div, div_neg_iff]; right; rw [hσ1] at hA1s; exact ⟨hA1s, hBC⟩
  have sB : lB * σ < 0 := by
    rw [hlB, div_mul_eq_mul_div, div_neg_iff]; right; rw [hσ2] at hB1s; exact ⟨hB1s, hCA⟩
  have sC : 0 < lC * σ := by
    rw [hlC, div_mul_eq_mul_div]; apply div_pos _ hBC; rw [hσ1] at hA2s; exact hA2s
  have sD : 0 < lD * σ := by
    rw [hlD, div_mul_eq_mul_div]; apply div_pos _ hCA; rw [hσ2] at hB2s; exact hB2s
  have same : ∀ x y : ℝ, x ^ 2 = 3 / 4 → y ^ 2 = 3 / 4 → x * σ < 0 → y * σ < 0 → x = y := by
    intro x y hx hy ax ay
    have : (x - y) * (x + y) = 0 := by linear_combination hx - hy
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exfalso
      have : x * σ + y * σ = 0 := by rw [← add_mul, h, zero_mul]
      linarith
  have same' : ∀ x y : ℝ, x ^ 2 = 3 / 4 → y ^ 2 = 3 / 4 → x * σ < 0 → 0 < y * σ → y = -x := by
    intro x y hx hy ax ay
    have : (y + x) * (y - x) = 0 := by linear_combination hy - hx
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exfalso; have e : y = x := by linarith
      rw [e] at ay; linarith
  have eBA : lB = lA := (same lA lB lA2 lB2 sA sB).symm
  have eC : lC = -lA := same' lA lC lA2 lC2 sA sC
  have eD : lD = -lA := same' lB lD lB2 lD2 sB sD |>.trans (by rw [eBA])
  -- normalized coordinates
  set w1 := B.1 - A.1 with hw1
  set w2 := B.2 - A.2 with hw2
  have hn : sqDist A B = w1 ^ 2 + w2 ^ 2 := by unfold sqDist; simp only [hw1, hw2]; ring
  have hnpos : 0 < sqDist A B := hAB
  set n := sqDist A B with hndef
  have hn0 : w1 ^ 2 + w2 ^ 2 ≠ 0 := by rw [← hn]; exact hnpos.ne'
  set p := (w1 * (C.1 - A.1) + w2 * (C.2 - A.2)) / n with hp
  set q := (w1 * (C.2 - A.2) - w2 * (C.1 - A.1)) / n with hq
  have eC' : Phi A B (p, q) = C := by
    unfold Phi; ext <;> simp only [hp, hq, hw1, hw2] <;> rw [hn] at * <;> field_simp <;> ring
  have eA' := Phi_zero A B
  have eB' := Phi_one A B
  have hcr : σ = n * q := by
    have := cross_Phi A B (0,0) (1,0) (p,q)
    rw [Phi_zero, Phi_one, eC'] at this
    rw [hσ]; rw [this]; unfold cross; simp only; ring
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hcr; exact hc hcr
  have sd : ∀ u v : ℝ × ℝ, sqDist (Phi A B u) (Phi A B v) = n * sqDist u v := sqDist_Phi A B
  have hBC' : sqDist B C = n * ((p-1)^2+q^2) := by
    have := sd (1,0) (p,q); rw [eB', eC'] at this; rw [this]; unfold sqDist; simp only; ring
  have hCA' : sqDist C A = n * (p^2+q^2) := by
    have := sd (p,q) (0,0); rw [eA', eC'] at this; rw [this]; unfold sqDist; simp only; ring
  have k1 : 2*p-1 ≠ 0 := by
    intro h; apply h2; rw [hBC', hCA']
    have e : p = 1/2 := by linarith
    rw [e]; ring
  have k2 : p^2-2*p+q^2 ≠ 0 := by
    intro h; apply h1; rw [hBC']; show sqDist A B = _
    rw [← hndef]; have : p^2 - 2*p + q^2 = 0 := h
    linear_combination (-n) * this
  have k3 : p^2+q^2-1 ≠ 0 := by
    intro h; apply h3; rw [hCA']; show _ = sqDist A B
    rw [← hndef]; have : p^2 + q^2 - 1 = 0 := h
    linear_combination n * this
  have hl : lA ^ 2 = 3 / 4 := lA2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := core p q lA hl hq0 k1 k2 k3
  -- apexes in normalized form
  have fA1 : A₁ = Phi A B (A1n p q lA) := by
    rw [eA1, A1n_eq, Phi_apx, eB', eC']
  have fB1 : B₁ = Phi A B (B1n p q lA) := by
    rw [eB1, B1n_eq, Phi_apx, eC', eA', ← eBA]
  have fA2 : A₂ = Phi A B (A1n p q (-lA)) := by
    rw [eA2, A1n_eq, Phi_apx, eB', eC', eC]
  have fB2 : B₂ = Phi A B (B1n p q (-lA)) := by
    rw [eB2, B1n_eq, Phi_apx, eC', eA', eD]
  -- circumcentre and nine-point centre
  have da : ∀ u, sqDist (Phi A B u) A = n * sqDist u (0,0) := fun u => by
    have := sd u (0,0); rwa [eA'] at this
  have db : ∀ u, sqDist (Phi A B u) B = n * sqDist u (1,0) := fun u => by
    have := sd u (1,0); rwa [eB'] at this
  have dc : ∀ u, sqDist (Phi A B u) C = n * sqDist u (p,q) := fun u => by
    have := sd u (p,q); rwa [eC'] at this
  have hOn : O = Phi A B (On p q) := by
    refine TuriMath.LesterTheorem.EquivAux.eq_of_equidist hc hO1 hO2 ?_ ?_
    · rw [da, db, On_d1 p q hq0]
    · rw [db, dc, On_d2 p q hq0]
  have mBC : midpt B C = Phi A B (midpt (1,0) (p,q)) := by rw [← midpt_Phi, eB', eC']
  have mCA : midpt C A = Phi A B (midpt (p,q) (0,0)) := by rw [← midpt_Phi, eC', eA']
  have mAB : midpt A B = Phi A B (midpt (0,0) (1,0)) := by rw [← midpt_Phi, eA', eB']
  have hNn : N = Phi A B (Nn p q) := by
    have hm : cross (midpt B C) (midpt C A) (midpt A B) ≠ 0 := by
      rw [TuriMath.LesterTheorem.EquivAux.midpt_cross]; exact div_ne_zero hc four_ne_zero
    refine TuriMath.LesterTheorem.EquivAux.eq_of_equidist hm hN1 hN2 ?_ ?_
    · rw [mBC, mCA, sd, sd, Nn_d1 p q hq0]
    · rw [mCA, mAB, sd, sd, Nn_d2 p q hq0]
  refine ⟨Phi A B (Fn p q lA), Phi A B (Fn p q (-lA)), ?_, ?_, ?_, ?_,
    Phi A B (Pn p q), n * sqDist (Pn p q) (On p q), mul_pos hnpos c8, ?_, ?_, ?_, ?_⟩
  · have := cross_Phi A B (0,0) (A1n p q lA) (Fn p q lA)
    rw [c1, mul_zero, eA', ← fA1] at this; exact this
  · have := cross_Phi A B (1,0) (B1n p q lA) (Fn p q lA)
    rw [c2, mul_zero, eB', ← fB1] at this; exact this
  · have := cross_Phi A B (0,0) (A1n p q (-lA)) (Fn p q (-lA))
    rw [c3, mul_zero, eA', ← fA2] at this; exact this
  · have := cross_Phi A B (1,0) (B1n p q (-lA)) (Fn p q (-lA))
    rw [c4, mul_zero, eB', ← fB2] at this; exact this
  · rw [sd, c5]
  · rw [sd, c6]
  · rw [hOn, sd]
  · rw [hNn, sd, c7]

end TuriMath.LesterTheorem.Core

namespace TuriMath.LesterTheorem

/-- Lester's theorem (statement A). -/
theorem main : A.Statement := equiv.2 Core.B_true

end TuriMath.LesterTheorem
