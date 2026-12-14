import SphereWork.M633.Eval

namespace Sphere.Work.M633

open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

attribute [local irreducible] F_j2r evalTriJ1 evalFullH

def D_LAM : ℤ := 10000
def SP2_LO : ℤ := 567463690652006
def twoSp2B : Ball := (567463690652006, 1)

private theorem twoSp2B_eq : twoSp2B = qBall (2 * 1004001 * 1004001) 1000000000000 := by decide +kernel

lemma twoSp2B_in : InBall twoSp2B (2 * ((1004001 : ℝ) / 1000000) ^ 2) := by
  rw [twoSp2B_eq]
  exact inBall_eq (inBall_qBall (2 * 1004001 * 1004001) (by decide : 0 < 1000000000000)) (by norm_num)

lemma SP2_LO_le : (SP2_LO : ℝ) ≤ (S_nat : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2) := by
  unfold SP2_LO S_nat; norm_num

def zBall (k : ℤ) : Ball := (k * S_val, 0)
lemma zBall_in (k : ℤ) : InBall (zBall k) (k : ℝ) := by
  simp [InBall, zBall, S_val_eq, mul_comm]

def bScaleZ (k : ℤ) (b : Ball) : Ball := (k * b.1, k.natAbs * b.2)
lemma inBall_bScaleZ (k : ℤ) {b : Ball} {x : ℝ} (h : InBall b x) :
    InBall (bScaleZ k b) ((k : ℝ) * x) := by
  unfold InBall bScaleZ at *
  push_cast
  have hid : (S_nat : ℝ) * ((k : ℝ) * x) - (k : ℝ) * (b.1 : ℝ) = (k : ℝ) * ((S_nat : ℝ) * x - (b.1 : ℝ)) := by ring
  rw [hid, abs_mul]
  have hk : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  rw [hk]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

noncomputable def gramJ2R : J2R :=
  let a0 := liftD0 aLinR; let a1 := liftD1 aLinR; let a2 := liftD2 aLinR
  j2rAdd (j2rSub (j2rConst 1) (j2rAdd (j2rMul a0 a0) (j2rAdd (j2rMul a1 a1) (j2rMul a2 a2))))
         (j2rScale 2 (j2rMul a0 (j2rMul a1 a2)))

lemma hasJ2_gramJ2R (c δ : ℝ × ℝ × ℝ) : HasJ2 gramJ2R c δ :=
  hasJ2_add
    (hasJ2_sub (hasJ2_const 1 c δ)
      (hasJ2_add (hasJ2_mul (hasJ2_liftD0 has1D_aLinR) (hasJ2_liftD0 has1D_aLinR))
        (hasJ2_add (hasJ2_mul (hasJ2_liftD1 has1D_aLinR) (hasJ2_liftD1 has1D_aLinR))
                   (hasJ2_mul (hasJ2_liftD2 has1D_aLinR) (hasJ2_liftD2 has1D_aLinR)))))
    (hasJ2_scale 2 (hasJ2_mul (hasJ2_liftD0 has1D_aLinR)
      (hasJ2_mul (hasJ2_liftD1 has1D_aLinR) (hasJ2_liftD2 has1D_aLinR))))

lemma gramJ2R_v_eq (x : ℝ × ℝ × ℝ) :
    gramJ2R.v x = (1 - (aLin x.1) ^ 2) * (1 - (aLin x.2.1) ^ 2) - (aLin x.2.2 - aLin x.1 * aLin x.2.1) ^ 2 := by
  dsimp only [gramJ2R, j2rAdd, j2rSub, j2rConst, j2rMul, j2rScale, liftD0, liftD1, liftD2, aLinR, d1rAdd, d1rConst, d1rSc, id1D, aLin]
  ring

lemma gramJ2R_derivs (x : ℝ × ℝ × ℝ) :
    gramJ2R.g0 x = ((1004001 : ℝ) / 1000000) * (2 * (aLin x.2.1 * aLin x.2.2) - 2 * aLin x.1) ∧
    gramJ2R.g1 x = ((1004001 : ℝ) / 1000000) * (2 * (aLin x.1 * aLin x.2.2) - 2 * aLin x.2.1) ∧
    gramJ2R.g2 x = ((1004001 : ℝ) / 1000000) * (2 * (aLin x.1 * aLin x.2.1) - 2 * aLin x.2.2) ∧
    gramJ2R.h00 x = -(2 * ((1004001 : ℝ) / 1000000) ^ 2) ∧
    gramJ2R.h11 x = -(2 * ((1004001 : ℝ) / 1000000) ^ 2) ∧
    gramJ2R.h22 x = -(2 * ((1004001 : ℝ) / 1000000) ^ 2) ∧
    gramJ2R.h01 x = (2 * ((1004001 : ℝ) / 1000000) ^ 2) * aLin x.2.2 ∧
    gramJ2R.h02 x = (2 * ((1004001 : ℝ) / 1000000) ^ 2) * aLin x.2.1 ∧
    gramJ2R.h12 x = (2 * ((1004001 : ℝ) / 1000000) ^ 2) * aLin x.1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [gramJ2R, j2rAdd, j2rSub, j2rConst, j2rMul, j2rScale, liftD0, liftD1, liftD2, aLinR, d1rAdd, d1rConst, d1rSc, id1D, aLin]; ring)

noncomputable def ord01J2R : J2R := j2rSub (liftD1 id1D) (liftD0 id1D)
noncomputable def ord12J2R : J2R := j2rSub (liftD2 id1D) (liftD1 id1D)

lemma hasJ2_ord01J2R (c δ : ℝ × ℝ × ℝ) : HasJ2 ord01J2R c δ :=
  hasJ2_sub (hasJ2_liftD1 has1D_id) (hasJ2_liftD0 has1D_id)
lemma hasJ2_ord12J2R (c δ : ℝ × ℝ × ℝ) : HasJ2 ord12J2R c δ :=
  hasJ2_sub (hasJ2_liftD2 has1D_id) (hasJ2_liftD1 has1D_id)

noncomputable def PhiJ2R (lam0 l1 l2 : ℝ) : J2R :=
  j2rAdd (j2rScale (D_LAM : ℝ) F_j2r)
    (j2rAdd (j2rScale lam0 gramJ2R)
      (j2rAdd (j2rScale l1 ord01J2R) (j2rScale l2 ord12J2R)))

lemma hasJ2_PhiJ2R (lam0 l1 l2 : ℝ) (c δ : ℝ × ℝ × ℝ) : HasJ2 (PhiJ2R lam0 l1 l2) c δ :=
  hasJ2_add (hasJ2_scale _ (hasJ2_F_j2r c δ))
    (hasJ2_add (hasJ2_scale _ (hasJ2_gramJ2R c δ))
      (hasJ2_add (hasJ2_scale _ (hasJ2_ord01J2R c δ)) (hasJ2_scale _ (hasJ2_ord12J2R c δ))))

private lemma PhiJ2R_v_eq (lam0 l1 l2 : ℝ) (x : ℝ × ℝ × ℝ) :
    (PhiJ2R lam0 l1 l2).v x =
      (D_LAM : ℝ) * F_j2r.v x + lam0 * gramJ2R.v x + l1 * (x.2.1 - x.1) + l2 * (x.2.2 - x.2.1) := by
  dsimp only [PhiJ2R, j2rAdd, j2rScale, ord01J2R, ord12J2R, j2rSub, liftD0, liftD1, liftD2, id1D]; ring

private lemma PhiJ2R_g_eq (lam0 l1 l2 : ℝ) (x : ℝ × ℝ × ℝ) :
    (PhiJ2R lam0 l1 l2).g0 x = (D_LAM : ℝ) * F_j2r.g0 x + (lam0 * gramJ2R.g0 x - l1) ∧
    (PhiJ2R lam0 l1 l2).g1 x = (D_LAM : ℝ) * F_j2r.g1 x + (lam0 * gramJ2R.g1 x + (l1 - l2)) ∧
    (PhiJ2R lam0 l1 l2).g2 x = (D_LAM : ℝ) * F_j2r.g2 x + (lam0 * gramJ2R.g2 x + l2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [PhiJ2R, j2rAdd, j2rScale, ord01J2R, ord12J2R, j2rSub, liftD0, liftD1, liftD2, id1D]; ring)

private lemma PhiJ2R_h_eq (lam0 l1 l2 : ℝ) (y : ℝ × ℝ × ℝ) :
    (PhiJ2R lam0 l1 l2).h00 y = (D_LAM : ℝ) * F_j2r.h00 y - lam0 * (2 * ((1004001 : ℝ) / 1000000) ^ 2) ∧
    (PhiJ2R lam0 l1 l2).h11 y = (D_LAM : ℝ) * F_j2r.h11 y - lam0 * (2 * ((1004001 : ℝ) / 1000000) ^ 2) ∧
    (PhiJ2R lam0 l1 l2).h22 y = (D_LAM : ℝ) * F_j2r.h22 y - lam0 * (2 * ((1004001 : ℝ) / 1000000) ^ 2) ∧
    (PhiJ2R lam0 l1 l2).h01 y = (D_LAM : ℝ) * F_j2r.h01 y + lam0 * (2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.2) ∧
    (PhiJ2R lam0 l1 l2).h02 y = (D_LAM : ℝ) * F_j2r.h02 y + lam0 * (2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.1) ∧
    (PhiJ2R lam0 l1 l2).h12 y = (D_LAM : ℝ) * F_j2r.h12 y + lam0 * (2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.1) := by
  have hgd := gramJ2R_derivs y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [PhiJ2R, j2rAdd, j2rScale, ord01J2R, ord12J2R, j2rSub, liftD0, liftD1, liftD2, id1D];
     simp only [hgd.2.2.2.1, hgd.2.2.2.2.1, hgd.2.2.2.2.2.1, hgd.2.2.2.2.2.2.1, hgd.2.2.2.2.2.2.2.1, hgd.2.2.2.2.2.2.2.2]; ring)

lemma le_PhiJ2R_v {lam0 l1 l2 : ℝ} (h0 : 0 ≤ lam0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2)
    {x : ℝ × ℝ × ℝ} (hord01 : x.1 ≤ x.2.1) (hord12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    (D_LAM : ℝ) * F_j2r.v x ≤ (PhiJ2R lam0 l1 l2).v x := by
  rw [PhiJ2R_v_eq]
  have hA : 0 ≤ lam0 * gramJ2R.v x := mul_nonneg h0 hgram
  have hB : 0 ≤ l1 * (x.2.1 - x.1) := mul_nonneg h1 (sub_nonneg.mpr hord01)
  have hC : 0 ≤ l2 * (x.2.2 - x.2.1) := mul_nonneg h2 (sub_nonneg.mpr hord12)
  linarith

def evalGramPt (u0 u1 u2 : Ball) : Ball × Ball × Ball × Ball :=
  let a0 := bAdd loB (bMul spanB u0)
  let a1 := bAdd loB (bMul spanB u1)
  let a2 := bAdd loB (bMul spanB u2)
  let sq0 := bMul a0 a0; let sq1 := bMul a1 a1; let sq2 := bMul a2 a2
  let p012 := bMul twoB (bMul a0 (bMul a1 a2))
  let gv := bAdd (bSub oneB (bAdd sq0 (bAdd sq1 sq2))) p012
  let dg0 := bMul spanB (bSub (bMul twoB (bMul a1 a2)) (bMul twoB a0))
  let dg1 := bMul spanB (bSub (bMul twoB (bMul a0 a2)) (bMul twoB a1))
  let dg2 := bMul spanB (bSub (bMul twoB (bMul a0 a1)) (bMul twoB a2))
  (gv, dg0, dg1, dg2)

lemma evalGramPt_sound {u0 u1 u2 : Ball} {x : ℝ × ℝ × ℝ}
    (hu0 : InBall u0 x.1) (hu1 : InBall u1 x.2.1) (hu2 : InBall u2 x.2.2) :
    let r := evalGramPt u0 u1 u2
    InBall r.1 (gramJ2R.v x) ∧ InBall r.2.1 (gramJ2R.g0 x) ∧
    InBall r.2.2.1 (gramJ2R.g1 x) ∧ InBall r.2.2.2 (gramJ2R.g2 x) := by
  have ha0 : InBall (bAdd loB (bMul spanB u0)) (aLin x.1) := by
    simpa [aLin, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_add loB_in (inBall_mul spanB_in hu0)
  have ha1 : InBall (bAdd loB (bMul spanB u1)) (aLin x.2.1) := by
    simpa [aLin, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_add loB_in (inBall_mul spanB_in hu1)
  have ha2 : InBall (bAdd loB (bMul spanB u2)) (aLin x.2.2) := by
    simpa [aLin, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_add loB_in (inBall_mul spanB_in hu2)
  have hd := gramJ2R_derivs x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gramJ2R_v_eq]
    have hg := inBall_add (inBall_sub oneB_in (inBall_add (inBall_mul ha0 ha0) (inBall_add (inBall_mul ha1 ha1) (inBall_mul ha2 ha2))))
      (inBall_mul twoB_in (inBall_mul ha0 (inBall_mul ha1 ha2)))
    exact inBall_eq hg (by ring)
  · rw [hd.1]
    exact inBall_mul spanB_in (inBall_sub (inBall_mul twoB_in (inBall_mul ha1 ha2)) (inBall_mul twoB_in ha0))
  · rw [hd.2.1]
    exact inBall_mul spanB_in (inBall_sub (inBall_mul twoB_in (inBall_mul ha0 ha2)) (inBall_mul twoB_in ha1))
  · rw [hd.2.2.1]
    exact inBall_mul spanB_in (inBall_sub (inBall_mul twoB_in (inBall_mul ha0 ha1)) (inBall_mul twoB_in ha2))

def InUBox (i0 w0 i1 w1 i2 w2 : ℕ) (x : ℝ × ℝ × ℝ) : Prop :=
  ((i0 : ℝ) / w0 ≤ x.1 ∧ x.1 ≤ ((i0 + 1 : ℕ) : ℝ) / w0) ∧
  ((i1 : ℝ) / w1 ≤ x.2.1 ∧ x.2.1 ≤ ((i1 + 1 : ℕ) : ℝ) / w1) ∧
  ((i2 : ℝ) / w2 ≤ x.2.2 ∧ x.2.2 ≤ ((i2 + 1 : ℕ) : ℝ) / w2)

private lemma nat_half_div (i w : ℕ) :
    ((2 * i : ℕ) : ℝ) / ((2 * w : ℕ) : ℝ) = (i : ℝ) / (w : ℝ) := by
  push_cast; exact mul_div_mul_left (i : ℝ) (w : ℝ) two_ne_zero

private lemma nat_half_div_succ (i w : ℕ) :
    ((2 * i + 1 + 1 : ℕ) : ℝ) / ((2 * w : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) / (w : ℝ) := by
  push_cast
  rw [show (2 : ℝ) * i + 1 + 1 = 2 * ((i : ℝ) + 1) by ring]
  exact mul_div_mul_left ((i : ℝ) + 1) (w : ℝ) two_ne_zero

lemma inUBox_split0L {i0 w0 i1 w1 i2 w2 : ℕ} {x : ℝ × ℝ × ℝ} (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : x.1 ≤ ((2 * i0 + 1 : ℕ) : ℝ) / (2 * w0)) : InUBox (2 * i0) (2 * w0) i1 w1 i2 w2 x := by
  refine ⟨⟨?_, ?_⟩, h.2⟩
  · rw [nat_half_div]; exact h.1.1
  · convert hx using 1; push_cast; rfl

lemma inUBox_split0R {i0 w0 i1 w1 i2 w2 : ℕ} {x : ℝ × ℝ × ℝ} (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : ((2 * i0 + 1 : ℕ) : ℝ) / (2 * w0) ≤ x.1) : InUBox (2 * i0 + 1) (2 * w0) i1 w1 i2 w2 x := by
  refine ⟨⟨?_, ?_⟩, h.2⟩
  · convert hx using 1; push_cast; rfl
  · rw [nat_half_div_succ]; exact h.1.2

lemma inUBox_split1L {i0 w0 i1 w1 i2 w2 : ℕ} {x : ℝ × ℝ × ℝ} (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : x.2.1 ≤ ((2 * i1 + 1 : ℕ) : ℝ) / (2 * w1)) : InUBox i0 w0 (2 * i1) (2 * w1) i2 w2 x := by
  refine ⟨h.1, ⟨?_, ?_⟩, h.2.2⟩
  · rw [nat_half_div]; exact h.2.1.1
  · convert hx using 1; push_cast; rfl

lemma inUBox_split1R {i0 w0 i1 w1 i2 w2 : ℕ} {x : ℝ × ℝ × ℝ} (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : ((2 * i1 + 1 : ℕ) : ℝ) / (2 * w1) ≤ x.2.1) : InUBox i0 w0 (2 * i1 + 1) (2 * w1) i2 w2 x := by
  refine ⟨h.1, ⟨?_, ?_⟩, h.2.2⟩
  · convert hx using 1; push_cast; rfl
  · rw [nat_half_div_succ]; exact h.2.1.2

lemma inUBox_split2L {i0 w0 i1 w1 i2 w2 : ℕ} {x : ℝ × ℝ × ℝ} (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : x.2.2 ≤ ((2 * i2 + 1 : ℕ) : ℝ) / (2 * w2)) : InUBox i0 w0 i1 w1 (2 * i2) (2 * w2) x := by
  refine ⟨h.1, h.2.1, ⟨?_, ?_⟩⟩
  · rw [nat_half_div]; exact h.2.2.1
  · convert hx using 1; push_cast; rfl

lemma inUBox_split2R {i0 w0 i1 w1 i2 w2 : ℕ} {x : ℝ × ℝ × ℝ} (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : ((2 * i2 + 1 : ℕ) : ℝ) / (2 * w2) ≤ x.2.2) : InUBox i0 w0 i1 w1 (2 * i2 + 1) (2 * w2) x := by
  refine ⟨h.1, h.2.1, ⟨?_, ?_⟩⟩
  · convert hx using 1; push_cast; rfl
  · rw [nat_half_div_succ]; exact h.2.2.2

lemma inUBox_split0L_sub {i0 w0 i1 w1 i2 w2 : ℕ} (hw : 0 < w0) {y : ℝ × ℝ × ℝ}
    (hy : InUBox (2 * i0) (2 * w0) i1 w1 i2 w2 y) : InUBox i0 w0 i1 w1 i2 w2 y := by
  have hwR : (0 : ℝ) < w0 := by exact_mod_cast hw
  refine ⟨⟨(nat_half_div i0 w0) ▸ hy.1.1, ?_⟩, hy.2⟩
  have h := hy.1.2; push_cast at h ⊢
  linarith [show ((2 * (i0 : ℝ) + 1) / (2 * (w0 : ℝ))) ≤ ((i0 : ℝ) + 1) / w0 by field_simp [hwR.ne']; linarith]

lemma inUBox_split0R_sub {i0 w0 i1 w1 i2 w2 : ℕ} (hw : 0 < w0) {y : ℝ × ℝ × ℝ}
    (hy : InUBox (2 * i0 + 1) (2 * w0) i1 w1 i2 w2 y) : InUBox i0 w0 i1 w1 i2 w2 y := by
  have hwR : (0 : ℝ) < w0 := by exact_mod_cast hw
  refine ⟨⟨?_, (nat_half_div_succ i0 w0) ▸ hy.1.2⟩, hy.2⟩
  have h := hy.1.1; push_cast at h ⊢
  linarith [show (i0 : ℝ) / w0 ≤ (2 * (i0 : ℝ) + 1) / (2 * (w0 : ℝ)) by field_simp [hwR.ne']; linarith]

lemma inUBox_split1L_sub {i0 w0 i1 w1 i2 w2 : ℕ} (hw : 0 < w1) {y : ℝ × ℝ × ℝ}
    (hy : InUBox i0 w0 (2 * i1) (2 * w1) i2 w2 y) : InUBox i0 w0 i1 w1 i2 w2 y := by
  have hwR : (0 : ℝ) < w1 := by exact_mod_cast hw
  refine ⟨hy.1, ⟨(nat_half_div i1 w1) ▸ hy.2.1.1, ?_⟩, hy.2.2⟩
  have h := hy.2.1.2; push_cast at h ⊢
  linarith [show ((2 * (i1 : ℝ) + 1) / (2 * (w1 : ℝ))) ≤ ((i1 : ℝ) + 1) / w1 by field_simp [hwR.ne']; linarith]

lemma inUBox_split1R_sub {i0 w0 i1 w1 i2 w2 : ℕ} (hw : 0 < w1) {y : ℝ × ℝ × ℝ}
    (hy : InUBox i0 w0 (2 * i1 + 1) (2 * w1) i2 w2 y) : InUBox i0 w0 i1 w1 i2 w2 y := by
  have hwR : (0 : ℝ) < w1 := by exact_mod_cast hw
  refine ⟨hy.1, ⟨?_, (nat_half_div_succ i1 w1) ▸ hy.2.1.2⟩, hy.2.2⟩
  have h := hy.2.1.1; push_cast at h ⊢
  linarith [show (i1 : ℝ) / w1 ≤ (2 * (i1 : ℝ) + 1) / (2 * (w1 : ℝ)) by field_simp [hwR.ne']; linarith]

lemma inUBox_split2L_sub {i0 w0 i1 w1 i2 w2 : ℕ} (hw : 0 < w2) {y : ℝ × ℝ × ℝ}
    (hy : InUBox i0 w0 i1 w1 (2 * i2) (2 * w2) y) : InUBox i0 w0 i1 w1 i2 w2 y := by
  have hwR : (0 : ℝ) < w2 := by exact_mod_cast hw
  refine ⟨hy.1, hy.2.1, ⟨(nat_half_div i2 w2) ▸ hy.2.2.1, ?_⟩⟩
  have h := hy.2.2.2; push_cast at h ⊢
  linarith [show ((2 * (i2 : ℝ) + 1) / (2 * (w2 : ℝ))) ≤ ((i2 : ℝ) + 1) / w2 by field_simp [hwR.ne']; linarith]

lemma inUBox_split2R_sub {i0 w0 i1 w1 i2 w2 : ℕ} (hw : 0 < w2) {y : ℝ × ℝ × ℝ}
    (hy : InUBox i0 w0 i1 w1 (2 * i2 + 1) (2 * w2) y) : InUBox i0 w0 i1 w1 i2 w2 y := by
  have hwR : (0 : ℝ) < w2 := by exact_mod_cast hw
  refine ⟨hy.1, hy.2.1, ⟨?_, (nat_half_div_succ i2 w2) ▸ hy.2.2.2⟩⟩
  have h := hy.2.2.1; push_cast at h ⊢
  linarith [show (i2 : ℝ) / w2 ≤ (2 * (i2 : ℝ) + 1) / (2 * (w2 : ℝ)) by field_simp [hwR.ne']; linarith]

def checkOrd (i0 w0 i1 w1 i2 w2 : ℕ) : Bool :=
  decide ((i1 + 1) * w0 < i0 * w1) || decide ((i2 + 1) * w1 < i1 * w2)

lemma checkOrd_sound {i0 w0 i1 w1 i2 w2 : ℕ} (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hok : checkOrd i0 w0 i1 w1 i2 w2 = true) {x : ℝ × ℝ × ℝ}
    (hx : InUBox i0 w0 i1 w1 i2 w2 x) (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) : False := by
  unfold checkOrd at hok; simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  have hw0R : (0 : ℝ) < w0 := by exact_mod_cast hw0
  have hw1R : (0 : ℝ) < w1 := by exact_mod_cast hw1
  have hw2R : (0 : ℝ) < w2 := by exact_mod_cast hw2
  rcases hok with h | h
  · have hR : ((i1 + 1 : ℕ) : ℝ) * w0 < (i0 : ℝ) * w1 := by exact_mod_cast h
    have hlo : (i0 : ℝ) / w0 ≤ x.2.1 := le_trans hx.1.1 ho01
    have hhi : x.2.1 ≤ ((i1 + 1 : ℕ) : ℝ) / w1 := hx.2.1.2
    have hlt : ((i1 + 1 : ℕ) : ℝ) / w1 < (i0 : ℝ) / w0 := (div_lt_div_iff₀ hw1R hw0R).mpr hR
    linarith
  · have hR : ((i2 + 1 : ℕ) : ℝ) * w1 < (i1 : ℝ) * w2 := by exact_mod_cast h
    have hlo : (i1 : ℝ) / w1 ≤ x.2.2 := le_trans hx.2.1.1 ho12
    have hhi : x.2.2 ≤ ((i2 + 1 : ℕ) : ℝ) / w2 := hx.2.2.2
    have hlt : ((i2 + 1 : ℕ) : ℝ) / w2 < (i1 : ℝ) / w1 := (div_lt_div_iff₀ hw2R hw1R).mpr hR
    linarith

def checkGeomB (a0 a1 a2 : Ball) : Bool :=
  let o0 := bSub oneB (bMul a0 a0)
  let o1 := bSub oneB (bMul a1 a1)
  let cab := bSub a2 (bMul a0 a1)
  decide (bUp (bSub (bMul o0 o1) (bMul cab cab)) < 0)

def checkGeom (i0 w0 i1 w1 i2 w2 : ℕ) : Bool :=
  checkGeomB (bAdd loB (bMul spanB (boxBall i0 w0)))
    (bAdd loB (bMul spanB (boxBall i1 w1)))
    (bAdd loB (bMul spanB (boxBall i2 w2)))

private lemma checkGeom_aux (a0 a1 a2 : Ball) (x : ℝ × ℝ × ℝ)
    (ha0 : InBall a0 (aLin x.1)) (ha1 : InBall a1 (aLin x.2.1)) (ha2 : InBall a2 (aLin x.2.2))
    (hok : checkGeomB a0 a1 a2 = true)
    (hg : 0 ≤ gramJ2R.v x) : False := by
  have hok' : bUp (bSub (bMul (bSub oneB (bMul a0 a0)) (bSub oneB (bMul a1 a1)))
      (bMul (bSub a2 (bMul a0 a1)) (bSub a2 (bMul a0 a1)))) < 0 := of_decide_eq_true hok
  let o0 := bSub oneB (bMul a0 a0)
  let o1 := bSub oneB (bMul a1 a1)
  let cab := bSub a2 (bMul a0 a1)
  let g := bSub (bMul o0 o1) (bMul cab cab)
  have hgr := inBall_sub (inBall_mul (inBall_sub oneB_in (inBall_mul ha0 ha0)) (inBall_sub oneB_in (inBall_mul ha1 ha1)))
    (inBall_mul (inBall_sub ha2 (inBall_mul ha0 ha1)) (inBall_sub ha2 (inBall_mul ha0 ha1)))
  have hgr' : InBall g (gramJ2R.v x) := inBall_eq hgr (by rw [gramJ2R_v_eq]; ring)
  have hup := inBall_le_bUp hgr'
  have hneg : (bUp g : ℝ) < 0 := by exact_mod_cast hok'
  have hm : (S_nat : ℝ) * gramJ2R.v x < 0 := lt_of_le_of_lt hup hneg
  have hpos : 0 ≤ (S_nat : ℝ) * gramJ2R.v x := mul_nonneg S_posR.le hg
  linarith only [hm, hpos]

attribute [local irreducible] PhiJ2R checkGeomB

lemma checkGeom_sound {i0 w0 i1 w1 i2 w2 : ℕ} (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hok : checkGeom i0 w0 i1 w1 i2 w2 = true) {x : ℝ × ℝ × ℝ}
    (hx : InUBox i0 w0 i1 w1 i2 w2 x) (hg : 0 ≤ gramJ2R.v x) : False := by
  let a0 := bAdd loB (bMul spanB (boxBall i0 w0))
  let a1 := bAdd loB (bMul spanB (boxBall i1 w1))
  let a2 := bAdd loB (bMul spanB (boxBall i2 w2))
  have hb0 := inBall_boxBall hw0 hx.1.1 hx.1.2
  have hb1 := inBall_boxBall hw1 hx.2.1.1 hx.2.1.2
  have hb2 := inBall_boxBall hw2 hx.2.2.1 hx.2.2.2
  have ha0 : InBall a0 (aLin x.1) := by
    simpa [a0, aLin, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_add loB_in (inBall_mul spanB_in hb0)
  have ha1 : InBall a1 (aLin x.2.1) := by
    simpa [a1, aLin, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_add loB_in (inBall_mul spanB_in hb1)
  have ha2 : InBall a2 (aLin x.2.2) := by
    simpa [a2, aLin, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_add loB_in (inBall_mul spanB_in hb2)
  exact checkGeom_aux a0 a1 a2 x ha0 ha1 ha2 hok hg

def leafTotRaw (w0 w1 w2 : ℕ) (H : HMat) (lam0N l1N l2N : ℕ)
    (ptJ : J1) (gp : Ball × Ball × Ball × Ball) (a0m a1m a2m : ℤ) (u0 u1 u2 : Ball) : ℤ :=
  let vB := bAdd (bScaleZ D_LAM ptJ.v) (bAdd (bScaleZ lam0N gp.1)
    (bAdd (bScaleZ l1N (bSub u1 u0)) (bScaleZ l2N (bSub u2 u1))))
  let g0B := bAdd (bScaleZ D_LAM ptJ.g0) (bSub (bScaleZ lam0N gp.2.1) (zBall l1N))
  let g1B := bAdd (bScaleZ D_LAM ptJ.g1) (bAdd (bScaleZ lam0N gp.2.2.1) (bSub (zBall l1N) (zBall l2N)))
  let g2B := bAdd (bScaleZ D_LAM ptJ.g2) (bAdd (bScaleZ lam0N gp.2.2.2) (zBall l2N))
  let q00 := max (0 : ℤ) (D_LAM * bUp H.h00 - (lam0N : ℤ) * SP2_LO)
  let q11 := max (0 : ℤ) (D_LAM * bUp H.h11 - (lam0N : ℤ) * SP2_LO)
  let q22 := max (0 : ℤ) (D_LAM * bUp H.h22 - (lam0N : ℤ) * SP2_LO)
  let m01 := D_LAM * bAbs H.h01 + (lam0N : ℤ) * a2m
  let m02 := D_LAM * bAbs H.h02 + (lam0N : ℤ) * a1m
  let m12 := D_LAM * bAbs H.h12 + (lam0N : ℤ) * a0m
  bUp vB
    + idivUp (bAbs g0B) (2 * w0) + idivUp (bAbs g1B) (2 * w1) + idivUp (bAbs g2B) (2 * w2)
    + idivUp q00 (8 * w0 * w0) + idivUp q11 (8 * w1 * w1) + idivUp q22 (8 * w2 * w2)
    + idivUp m01 (4 * w0 * w1) + idivUp m02 (4 * w0 * w2) + idivUp m12 (4 * w1 * w2)

def aBound (i w : ℕ) : ℤ := bAbs (bMul twoSp2B (bAdd loB (bMul spanB (boxBall i w))))

private lemma aBound_prop {i w : ℕ} (hw : 0 < w) :
    0 ≤ aBound i w ∧ ∀ y, ((i : ℝ) / w ≤ y ∧ y ≤ ((i + 1 : ℕ) : ℝ) / w) →
      (S_nat : ℝ) * |2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y| ≤ aBound i w := by
  refine ⟨by unfold aBound bAbs; positivity, fun y hy => abs_inBall_le_bAbs (inBall_mul twoSp2B_in (by
    simpa [aLin, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      inBall_add loB_in (inBall_mul spanB_in (inBall_boxBall hw hy.1 hy.2))))⟩

def checkLeafB (w0 w1 w2 : ℕ) (H : HMat) (lam0N l1N l2N : ℕ)
    (ptJ : J1) (gp : Ball × Ball × Ball × Ball) (a0m a1m a2m : ℤ) (u0 u1 u2 : Ball) : Bool :=
  decide (leafTotRaw w0 w1 w2 H lam0N l1N l2N ptJ gp a0m a1m a2m u0 u1 u2 < 0)

def checkLeaf (i0 w0 i1 w1 i2 w2 : ℕ) (H : HMat) (lam0N l1N l2N : ℕ) : Bool :=
  let u0 := ptBall i0 w0; let u1 := ptBall i1 w1; let u2 := ptBall i2 w2
  checkLeafB w0 w1 w2 H lam0N l1N l2N (evalTriJ1 u0 u1 u2) (evalGramPt u0 u1 u2)
    (aBound i0 w0) (aBound i1 w1) (aBound i2 w2) u0 u1 u2

private lemma segPt_mem_box {i0 w0 i1 w1 i2 w2 : ℕ} (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2)
    {x : ℝ × ℝ × ℝ} (hx : InUBox i0 w0 i1 w1 i2 w2 x) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let c : ℝ × ℝ × ℝ := (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))
    let δ : ℝ × ℝ × ℝ := (x.1 - c.1, x.2.1 - c.2.1, x.2.2 - c.2.2)
    InUBox i0 w0 i1 w1 i2 w2 (segPt c δ s) ∧
    |δ.1| ≤ 1 / (2 * (w0 : ℝ)) ∧ |δ.2.1| ≤ 1 / (2 * (w1 : ℝ)) ∧ |δ.2.2| ≤ 1 / (2 * (w2 : ℝ)) := by
  have aux : ∀ {i w : ℕ} (hw : 0 < w) {u : ℝ}, ((i : ℝ) / w ≤ u ∧ u ≤ ((i + 1 : ℕ) : ℝ) / w) →
      let c := (2 * (i : ℝ) + 1) / (2 * w); let δ := u - c
      ((i : ℝ) / w ≤ c + s * δ ∧ c + s * δ ≤ ((i + 1 : ℕ) : ℝ) / w) ∧ |δ| ≤ 1 / (2 * (w : ℝ)) := by
    intro i w hw u ⟨hu1, hu2⟩ c δ
    have hwR : (0 : ℝ) < w := by exact_mod_cast hw
    have hc1 : (i : ℝ) / w ≤ c := by dsimp [c]; field_simp [hwR.ne']; linarith
    have hc2 : c ≤ ((i + 1 : ℕ) : ℝ) / w := by dsimp [c]; push_cast; field_simp [hwR.ne']; linarith
    have heq : c + s * δ = (1 - s) * c + s * u := by dsimp [δ]; ring
    have hs0 : 0 ≤ s := hs.1; have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [heq]; nlinarith
    · rw [heq]; nlinarith
    · rw [abs_le]; dsimp [δ, c]; push_cast at hu2; constructor <;>
        (field_simp [hwR.ne'] at hu1 hu2 ⊢; linarith)
  have h0 := aux hw0 hx.1; have h1 := aux hw1 hx.2.1; have h2 := aux hw2 hx.2.2
  exact ⟨⟨h0.1, h1.1, h2.1⟩, h0.2, h1.2, h2.2⟩

private lemma lin_term_le {w : ℕ} {gB : Ball} {d g : ℝ} (hw : 0 < w)
    (hd : |d| ≤ 1 / (2 * (w : ℝ))) (hg : InBall gB g) :
    d * g ≤ (idivUp (bAbs gB) (2 * w) : ℝ) / (S_nat : ℝ) := by
  have hS := S_posR
  have hw2 : 0 < 2 * w := Nat.mul_pos (by decide) hw
  have hgabs : (S_nat : ℝ) * |g| ≤ bAbs gB := abs_inBall_le_bAbs hg
  have hd_mul : |d * g| ≤ (1 / (2 * (w : ℝ))) * |g| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg g)
  have hmul : ((2 * w : ℕ) : ℝ) * ((S_nat : ℝ) * (d * g)) ≤ (bAbs gB : ℝ) := by
    have h1 : (S_nat : ℝ) * (d * g) ≤ (S_nat : ℝ) * |d * g| := mul_le_mul_of_nonneg_left (le_abs_self _) hS.le
    have h2 : (S_nat : ℝ) * |d * g| ≤ (S_nat : ℝ) * ((1 / (2 * (w : ℝ))) * |g|) := mul_le_mul_of_nonneg_left hd_mul hS.le
    have hwR : (0 : ℝ) < w := by exact_mod_cast hw
    have h3 : ((2 * w : ℕ) : ℝ) * ((S_nat : ℝ) * ((1 / (2 * (w : ℝ))) * |g|)) = (S_nat : ℝ) * |g| := by
      push_cast; field_simp [hwR.ne']
    have h4 : ((2 * w : ℕ) : ℝ) * ((S_nat : ℝ) * (d * g)) ≤ ((2 * w : ℕ) : ℝ) * ((S_nat : ℝ) * ((1 / (2 * (w : ℝ))) * |g|)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    linarith only [h3, h4, hgabs]
  have hid := le_idivUp hw2 hmul
  rw [le_div_iff₀ hS, mul_comm]
  exact hid

private lemma diag_quad_term_le {w : ℕ} {q : ℤ} {d h : ℝ} (hw : 0 < w)
    (hq0 : 0 ≤ q) (hd : |d| ≤ 1 / (2 * (w : ℝ))) (hh : (S_nat : ℝ) * h ≤ q) :
    d ^ 2 * h ≤ 2 * ((idivUp q (8 * w * w) : ℝ) / (S_nat : ℝ)) := by
  have hS := S_posR
  have hw8 : 0 < 8 * w * w := Nat.mul_pos (Nat.mul_pos (by decide) hw) hw
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hdsq : d ^ 2 ≤ (1 / (2 * (w : ℝ))) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg d) hd 2; simpa [sq_abs] using this
  have hqR : (0 : ℝ) ≤ (q : ℝ) / (S_nat : ℝ) := div_nonneg (by exact_mod_cast hq0) hS.le
  have hhR : h ≤ (q : ℝ) / (S_nat : ℝ) := (le_div_iff₀ hS).mpr (by rw [mul_comm]; exact hh)
  have hstep : d ^ 2 * h ≤ (1 / (2 * (w : ℝ))) ^ 2 * ((q : ℝ) / (S_nat : ℝ)) := by
    rcases le_or_gt h 0 with hn | hp
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hn).trans (mul_nonneg (sq_nonneg _) hqR)
    · exact mul_le_mul hdsq hhR hp.le (sq_nonneg _)
  let bound : ℝ := (1 / 2) * (1 / (2 * (w : ℝ))) ^ 2 * ((q : ℝ) / (S_nat : ℝ))
  have hid_hyp : ((8 * w * w : ℕ) : ℝ) * ((S_nat : ℝ) * bound) ≤ (q : ℝ) := by
    have heq : ((8 * w * w : ℕ) : ℝ) * ((S_nat : ℝ) * bound) = (q : ℝ) := by
      dsimp only [bound]; push_cast; field_simp [hwR.ne', hS.ne']; ring
    linarith only [heq]
  have hid := le_idivUp hw8 hid_hyp
  have hdiv : bound ≤ (idivUp q (8 * w * w) : ℝ) / (S_nat : ℝ) := by
    rw [le_div_iff₀ hS, mul_comm]; exact hid
  dsimp only [bound] at hdiv
  linarith only [hstep, hdiv]

private lemma cross_quad_term_le {wi wj : ℕ} {m : ℤ} {di dj h : ℝ} (hwi : 0 < wi) (hwj : 0 < wj)
    (_hm0 : 0 ≤ m) (hdi : |di| ≤ 1 / (2 * (wi : ℝ))) (hdj : |dj| ≤ 1 / (2 * (wj : ℝ)))
    (hh : (S_nat : ℝ) * |h| ≤ m) :
    2 * (di * dj * h) ≤ 2 * ((idivUp m (4 * wi * wj) : ℝ) / (S_nat : ℝ)) := by
  have hS := S_posR
  have hw4 : 0 < 4 * wi * wj := Nat.mul_pos (Nat.mul_pos (by decide) hwi) hwj
  have hwiR : (0 : ℝ) < wi := by exact_mod_cast hwi
  have hwjR : (0 : ℝ) < wj := by exact_mod_cast hwj
  have hdij : |di * dj| ≤ (1 / (2 * (wi : ℝ))) * (1 / (2 * (wj : ℝ))) := by
    rw [abs_mul]; exact mul_le_mul hdi hdj (abs_nonneg _) (by positivity)
  have hmR : |h| ≤ (m : ℝ) / (S_nat : ℝ) := (le_div_iff₀ hS).mpr (by rw [mul_comm]; exact hh)
  have habs : di * dj * h ≤ |di * dj| * |h| := by
    calc di * dj * h ≤ |di * dj * h| := le_abs_self _
    _ = |di * dj| * |h| := abs_mul _ _
  let bound : ℝ := (1 / (2 * (wi : ℝ))) * (1 / (2 * (wj : ℝ))) * ((m : ℝ) / (S_nat : ℝ))
  have hstep : di * dj * h ≤ bound :=
    habs.trans (mul_le_mul hdij hmR (abs_nonneg _) (by positivity))
  have hid_hyp : ((4 * wi * wj : ℕ) : ℝ) * ((S_nat : ℝ) * bound) ≤ (m : ℝ) := by
    have heq : ((4 * wi * wj : ℕ) : ℝ) * ((S_nat : ℝ) * bound) = (m : ℝ) := by
      dsimp only [bound]; push_cast; field_simp [hwiR.ne', hwjR.ne', hS.ne']; ring
    linarith only [heq]
  have hid := le_idivUp hw4 hid_hyp
  have hdiv : bound ≤ (idivUp m (4 * wi * wj) : ℝ) / (S_nat : ℝ) := by
    rw [le_div_iff₀ hS, mul_comm]; exact hid
  linarith only [hstep, hdiv]

private lemma checkLeaf_aux (Φ : J2R) (Fval : ℝ) {i0 w0 i1 w1 i2 w2 : ℕ}
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2)
    {x : ℝ × ℝ × ℝ} (hx : InUBox i0 w0 i1 w1 i2 w2 x)
    (hDP : (D_LAM : ℝ) * Fval ≤ Φ.v x)
    {vB g0B g1B g2B : Ball} {q00 q11 q22 m01 m02 m12 : ℤ}
    (hq00_nn : 0 ≤ q00) (hq11_nn : 0 ≤ q11) (hq22_nn : 0 ≤ q22)
    (hm01_nn : 0 ≤ m01) (hm02_nn : 0 ≤ m02) (hm12_nn : 0 ≤ m12)
    (htot_neg :
      bUp vB
        + idivUp (bAbs g0B) (2 * w0) + idivUp (bAbs g1B) (2 * w1) + idivUp (bAbs g2B) (2 * w2)
        + idivUp q00 (8 * w0 * w0) + idivUp q11 (8 * w1 * w1) + idivUp q22 (8 * w2 * w2)
        + idivUp m01 (4 * w0 * w1) + idivUp m02 (4 * w0 * w2) + idivUp m12 (4 * w1 * w2) < 0)
    (hΦ_J2 : HasJ2 Φ (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))
      (x.1 - (2 * (i0 : ℝ) + 1) / (2 * w0), x.2.1 - (2 * (i1 : ℝ) + 1) / (2 * w1), x.2.2 - (2 * (i2 : ℝ) + 1) / (2 * w2)))
    (hvB : InBall vB (Φ.v (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))))
    (hg0B : InBall g0B (Φ.g0 (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))))
    (hg1B : InBall g1B (Φ.g1 (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))))
    (hg2B : InBall g2B (Φ.g2 (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))))
    (hh_box : ∀ y, InUBox i0 w0 i1 w1 i2 w2 y →
      (S_nat : ℝ) * Φ.h00 y ≤ q00 ∧
      (S_nat : ℝ) * Φ.h11 y ≤ q11 ∧
      (S_nat : ℝ) * Φ.h22 y ≤ q22 ∧
      (S_nat : ℝ) * |Φ.h01 y| ≤ m01 ∧
      (S_nat : ℝ) * |Φ.h02 y| ≤ m02 ∧
      (S_nat : ℝ) * |Φ.h12 y| ≤ m12) :
    Fval < 0 := by
  have hS := S_posR
  let c : ℝ × ℝ × ℝ := (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))
  let δ : ℝ × ℝ × ℝ := (x.1 - c.1, x.2.1 - c.2.1, x.2.2 - c.2.2)
  have hPhi_J2 : HasJ2 Φ c δ := hΦ_J2
  let M : ℝ := 2 * (((idivUp q00 (8 * w0 * w0) : ℝ) / S_nat + (idivUp q11 (8 * w1 * w1) : ℝ) / S_nat + (idivUp q22 (8 * w2 * w2) : ℝ) / S_nat)
    + ((idivUp m01 (4 * w0 * w1) : ℝ) / S_nat + (idivUp m02 (4 * w0 * w2) : ℝ) / S_nat + (idivUp m12 (4 * w1 * w2) : ℝ) / S_nat))
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      δ.1 ^ 2 * Φ.h00 (segPt c δ s) + δ.2.1 ^ 2 * Φ.h11 (segPt c δ s) + δ.2.2 ^ 2 * Φ.h22 (segPt c δ s) +
      2 * (δ.1 * δ.2.1 * Φ.h01 (segPt c δ s) + δ.1 * δ.2.2 * Φ.h02 (segPt c δ s) +
        δ.2.1 * δ.2.2 * Φ.h12 (segPt c δ s)) ≤ M := by
    intro s hs
    have hseg := segPt_mem_box hw0 hw1 hw2 hx hs
    rcases hseg with ⟨hyBox, hd0, hd1, hd2⟩
    have hhy := hh_box (segPt c δ s) hyBox
    have ht0 := diag_quad_term_le hw0 hq00_nn hd0 hhy.1
    have ht1 := diag_quad_term_le hw1 hq11_nn hd1 hhy.2.1
    have ht2 := diag_quad_term_le hw2 hq22_nn hd2 hhy.2.2.1
    have hc01 := cross_quad_term_le hw0 hw1 hm01_nn hd0 hd1 hhy.2.2.2.1
    have hc02 := cross_quad_term_le hw0 hw2 hm02_nn hd0 hd2 hhy.2.2.2.2.1
    have hc12 := cross_quad_term_le hw1 hw2 hm12_nn hd1 hd2 hhy.2.2.2.2.2
    dsimp only [M]
    linarith only [ht0, ht1, ht2, hc01, hc02, hc12]
  have htay := taylor2_seg hPhi_J2 hM
  have hseg1 : segPt c δ 1 = x := by simp [segPt, c, δ]
  rw [hseg1] at htay
  have h012 := segPt_mem_box hw0 hw1 hw2 hx ⟨zero_le_one, le_rfl⟩
  have hl0 := lin_term_le hw0 h012.2.1 hg0B
  have hl1 := lin_term_le hw1 h012.2.2.1 hg1B
  have hl2 := lin_term_le hw2 h012.2.2.2 hg2B
  have hv_le : Φ.v c ≤ (bUp vB : ℝ) / (S_nat : ℝ) := (le_div_iff₀ hS).mpr (by rw [mul_comm]; exact inBall_le_bUp hvB)
  have htotR : ((bUp vB
    + idivUp (bAbs g0B) (2 * w0) + idivUp (bAbs g1B) (2 * w1) + idivUp (bAbs g2B) (2 * w2)
    + idivUp q00 (8 * w0 * w0) + idivUp q11 (8 * w1 * w1) + idivUp q22 (8 * w2 * w2)
    + idivUp m01 (4 * w0 * w1) + idivUp m02 (4 * w0 * w2) + idivUp m12 (4 * w1 * w2) : ℤ) : ℝ) < 0 := by
    exact_mod_cast htot_neg
  have hdiv_neg : ((bUp vB
    + idivUp (bAbs g0B) (2 * w0) + idivUp (bAbs g1B) (2 * w1) + idivUp (bAbs g2B) (2 * w2)
    + idivUp q00 (8 * w0 * w0) + idivUp q11 (8 * w1 * w1) + idivUp q22 (8 * w2 * w2)
    + idivUp m01 (4 * w0 * w1) + idivUp m02 (4 * w0 * w2) + idivUp m12 (4 * w1 * w2) : ℤ) : ℝ) / (S_nat : ℝ) < 0 :=
    div_neg_of_neg_of_pos htotR hS
  push_cast at hdiv_neg
  simp only [add_div] at hdiv_neg
  have hPhi_neg : Φ.v x < 0 := by
    dsimp only [M] at htay
    linarith only [htay, hv_le, hl0, hl1, hl2, hdiv_neg]
  have hDRpos : (0 : ℝ) < D_LAM := by unfold D_LAM; norm_num
  have hneg : (D_LAM : ℝ) * Fval < 0 := lt_of_le_of_lt hDP hPhi_neg
  by_contra hge
  push Not at hge
  exact absurd (mul_nonneg hDRpos.le hge) (not_le_of_gt hneg)

private lemma checkLeaf_param {i0 w0 i1 w1 i2 w2 : ℕ} {H : HMat} {lam0N l1N l2N : ℕ}
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (ptJ : J1) (gp : Ball × Ball × Ball × Ball) (a0m a1m a2m : ℤ) (u0 u1 u2 : Ball)
    (htotB : checkLeafB w0 w1 w2 H lam0N l1N l2N ptJ gp a0m a1m a2m u0 u1 u2 = true)
    (hu0 : InBall u0 ((2 * (i0 : ℝ) + 1) / (2 * w0)))
    (hu1 : InBall u1 ((2 * (i1 : ℝ) + 1) / (2 * w1)))
    (hu2 : InBall u2 ((2 * (i2 : ℝ) + 1) / (2 * w2)))
    (hptJ : InJ1 ptJ F_j2r (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2))))
    (hgp : InBall gp.1 (gramJ2R.v (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))) ∧
           InBall gp.2.1 (gramJ2R.g0 (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))) ∧
           InBall gp.2.2.1 (gramJ2R.g1 (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))) ∧
           InBall gp.2.2.2 (gramJ2R.g2 (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))))
    (ha0m : 0 ≤ a0m ∧ ∀ y, InUBox i0 w0 i1 w1 i2 w2 y → (S_nat : ℝ) * |2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.1| ≤ a0m)
    (ha1m : 0 ≤ a1m ∧ ∀ y, InUBox i0 w0 i1 w1 i2 w2 y → (S_nat : ℝ) * |2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.1| ≤ a1m)
    (ha2m : 0 ≤ a2m ∧ ∀ y, InUBox i0 w0 i1 w1 i2 w2 y → (S_nat : ℝ) * |2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.2| ≤ a2m)
    (hH : ∀ y, InUBox i0 w0 i1 w1 i2 w2 y → InHMat H F_j2r y)
    {x : ℝ × ℝ × ℝ} (hx : InUBox i0 w0 i1 w1 i2 w2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  have hS := S_posR
  have htot : leafTotRaw w0 w1 w2 H lam0N l1N l2N ptJ gp a0m a1m a2m u0 u1 u2 < 0 := of_decide_eq_true htotB
  unfold leafTotRaw at htot
  dsimp only at htot
  let c : ℝ × ℝ × ℝ := (((2 * (i0 : ℝ) + 1) / (2 * w0)), ((2 * (i1 : ℝ) + 1) / (2 * w1)), ((2 * (i2 : ℝ) + 1) / (2 * w2)))
  have hv_eq := PhiJ2R_v_eq (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ) c
  have hg_eq := PhiJ2R_g_eq (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ) c
  dsimp only [c] at hv_eq hg_eq
  have hvB : InBall (bAdd (bScaleZ D_LAM ptJ.v) (bAdd (bScaleZ lam0N gp.1)
      (bAdd (bScaleZ l1N (bSub u1 u0)) (bScaleZ l2N (bSub u2 u1)))))
      ((PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).v c) :=
    inBall_eq (inBall_add (inBall_bScaleZ D_LAM hptJ.1)
      (inBall_add (inBall_bScaleZ lam0N hgp.1)
        (inBall_add (inBall_bScaleZ l1N (inBall_sub hu1 hu0)) (inBall_bScaleZ l2N (inBall_sub hu2 hu1)))))
      (by dsimp only [c]; rw [hv_eq]; push_cast; ring)
  have hg0B : InBall (bAdd (bScaleZ D_LAM ptJ.g0) (bSub (bScaleZ lam0N gp.2.1) (zBall l1N)))
      ((PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).g0 c) :=
    inBall_eq (inBall_add (inBall_bScaleZ D_LAM hptJ.2.1)
      (inBall_sub (inBall_bScaleZ lam0N hgp.2.1) (zBall_in l1N)))
      (by dsimp only [c]; rw [hg_eq.1]; push_cast; ring)
  have hg1B : InBall (bAdd (bScaleZ D_LAM ptJ.g1) (bAdd (bScaleZ lam0N gp.2.2.1) (bSub (zBall l1N) (zBall l2N))))
      ((PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).g1 c) :=
    inBall_eq (inBall_add (inBall_bScaleZ D_LAM hptJ.2.2.1)
      (inBall_add (inBall_bScaleZ lam0N hgp.2.2.1) (inBall_sub (zBall_in l1N) (zBall_in l2N))))
      (by dsimp only [c]; rw [hg_eq.2.1]; push_cast; ring)
  have hg2B : InBall (bAdd (bScaleZ D_LAM ptJ.g2) (bAdd (bScaleZ lam0N gp.2.2.2) (zBall l2N)))
      ((PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).g2 c) :=
    inBall_eq (inBall_add (inBall_bScaleZ D_LAM hptJ.2.2.2)
      (inBall_add (inBall_bScaleZ lam0N hgp.2.2.2) (zBall_in l2N)))
      (by dsimp only [c]; rw [hg_eq.2.2]; push_cast; ring)
  have hDR : (0 : ℝ) ≤ D_LAM := by unfold D_LAM; norm_num
  have hlR : (0 : ℝ) ≤ lam0N := Nat.cast_nonneg _
  have hbox_h : ∀ y, InUBox i0 w0 i1 w1 i2 w2 y →
      (S_nat : ℝ) * (PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).h00 y ≤ max (0 : ℤ) (D_LAM * bUp H.h00 - (lam0N : ℤ) * SP2_LO) ∧
      (S_nat : ℝ) * (PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).h11 y ≤ max (0 : ℤ) (D_LAM * bUp H.h11 - (lam0N : ℤ) * SP2_LO) ∧
      (S_nat : ℝ) * (PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).h22 y ≤ max (0 : ℤ) (D_LAM * bUp H.h22 - (lam0N : ℤ) * SP2_LO) ∧
      (S_nat : ℝ) * |(PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).h01 y| ≤ D_LAM * bAbs H.h01 + (lam0N : ℤ) * a2m ∧
      (S_nat : ℝ) * |(PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).h02 y| ≤ D_LAM * bAbs H.h02 + (lam0N : ℤ) * a1m ∧
      (S_nat : ℝ) * |(PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)).h12 y| ≤ D_LAM * bAbs H.h12 + (lam0N : ℤ) * a0m := by
    intro y hyBox
    have hHy := hH y hyBox
    have hh := PhiJ2R_h_eq (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ) y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hh.1, mul_sub]
      have h1 := mul_le_mul_of_nonneg_left (inBall_le_bUp hHy.1) hDR
      have h2 := mul_le_mul_of_nonneg_left SP2_LO_le hlR
      have h3 : (S_nat : ℝ) * ((D_LAM : ℝ) * F_j2r.h00 y) - (S_nat : ℝ) * ((lam0N : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2)) ≤
          ((D_LAM * bUp H.h00 - (lam0N : ℤ) * SP2_LO : ℤ) : ℝ) := by push_cast; linarith only [h1, h2]
      exact h3.trans (by exact_mod_cast le_max_right (0 : ℤ) _)
    · rw [hh.2.1, mul_sub]
      have h1 := mul_le_mul_of_nonneg_left (inBall_le_bUp hHy.2.2.2.1) hDR
      have h2 := mul_le_mul_of_nonneg_left SP2_LO_le hlR
      have h3 : (S_nat : ℝ) * ((D_LAM : ℝ) * F_j2r.h11 y) - (S_nat : ℝ) * ((lam0N : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2)) ≤
          ((D_LAM * bUp H.h11 - (lam0N : ℤ) * SP2_LO : ℤ) : ℝ) := by push_cast; linarith only [h1, h2]
      exact h3.trans (by exact_mod_cast le_max_right (0 : ℤ) _)
    · rw [hh.2.2.1, mul_sub]
      have h1 := mul_le_mul_of_nonneg_left (inBall_le_bUp hHy.2.2.2.2.2) hDR
      have h2 := mul_le_mul_of_nonneg_left SP2_LO_le hlR
      have h3 : (S_nat : ℝ) * ((D_LAM : ℝ) * F_j2r.h22 y) - (S_nat : ℝ) * ((lam0N : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2)) ≤
          ((D_LAM * bUp H.h22 - (lam0N : ℤ) * SP2_LO : ℤ) : ℝ) := by push_cast; linarith only [h1, h2]
      exact h3.trans (by exact_mod_cast le_max_right (0 : ℤ) _)
    · rw [hh.2.2.2.1]
      have htri : |(D_LAM : ℝ) * F_j2r.h01 y + (lam0N : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.2)| ≤
          (D_LAM : ℝ) * |F_j2r.h01 y| + (lam0N : ℝ) * |2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.2| := by
        calc _ ≤ |(D_LAM : ℝ) * F_j2r.h01 y| + |(lam0N : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.2)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hDR, abs_of_nonneg hlR]
      have hb1 := mul_le_mul_of_nonneg_left (abs_inBall_le_bAbs hHy.2.1) hDR
      have hb2 := mul_le_mul_of_nonneg_left (ha2m.2 y hyBox) hlR
      have hmS := mul_le_mul_of_nonneg_left htri hS.le
      push_cast; linarith only [hmS, hb1, hb2]
    · rw [hh.2.2.2.2.1]
      have htri : |(D_LAM : ℝ) * F_j2r.h02 y + (lam0N : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.1)| ≤
          (D_LAM : ℝ) * |F_j2r.h02 y| + (lam0N : ℝ) * |2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.1| := by
        calc _ ≤ |(D_LAM : ℝ) * F_j2r.h02 y| + |(lam0N : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.2.1)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hDR, abs_of_nonneg hlR]
      have hb1 := mul_le_mul_of_nonneg_left (abs_inBall_le_bAbs hHy.2.2.1) hDR
      have hb2 := mul_le_mul_of_nonneg_left (ha1m.2 y hyBox) hlR
      have hmS := mul_le_mul_of_nonneg_left htri hS.le
      push_cast; linarith only [hmS, hb1, hb2]
    · rw [hh.2.2.2.2.2]
      have htri : |(D_LAM : ℝ) * F_j2r.h12 y + (lam0N : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.1)| ≤
          (D_LAM : ℝ) * |F_j2r.h12 y| + (lam0N : ℝ) * |2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.1| := by
        calc _ ≤ |(D_LAM : ℝ) * F_j2r.h12 y| + |(lam0N : ℝ) * (2 * ((1004001 : ℝ) / 1000000) ^ 2 * aLin y.1)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hDR, abs_of_nonneg hlR]
      have hb1 := mul_le_mul_of_nonneg_left (abs_inBall_le_bAbs hHy.2.2.2.2.1) hDR
      have hb2 := mul_le_mul_of_nonneg_left (ha0m.2 y hyBox) hlR
      have hmS := mul_le_mul_of_nonneg_left htri hS.le
      push_cast; linarith only [hmS, hb1, hb2]
  exact checkLeaf_aux (PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ)) (F_j2r.v x)
    hw0 hw1 hw2 hx (le_PhiJ2R_v (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ho01 ho12 hgram)
    (le_max_left 0 _) (le_max_left 0 _) (le_max_left 0 _)
    (by unfold D_LAM bAbs; nlinarith [show (0 : ℤ) ≤ H.h01.1.natAbs from Nat.cast_nonneg _, ha2m.1])
    (by unfold D_LAM bAbs; nlinarith [show (0 : ℤ) ≤ H.h02.1.natAbs from Nat.cast_nonneg _, ha1m.1])
    (by unfold D_LAM bAbs; nlinarith [show (0 : ℤ) ≤ H.h12.1.natAbs from Nat.cast_nonneg _, ha0m.1])
    htot (hasJ2_PhiJ2R (lam0N : ℝ) (l1N : ℝ) (l2N : ℝ) _ _) hvB hg0B hg1B hg2B
    (fun y hy => by simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hbox_h y hy)

attribute [local irreducible] ptBall aBound evalGramPt leafTotRaw checkLeafB

lemma checkLeaf_sound {i0 w0 i1 w1 i2 w2 : ℕ} {H : HMat} {lam0N l1N l2N : ℕ}
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hok : checkLeaf i0 w0 i1 w1 i2 w2 H lam0N l1N l2N = true)
    (hH : ∀ y, InUBox i0 w0 i1 w1 i2 w2 y → InHMat H F_j2r y)
    {x : ℝ × ℝ × ℝ} (hx : InUBox i0 w0 i1 w1 i2 w2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  have hu0 := inBall_ptBall i0 hw0
  have hu1 := inBall_ptBall i1 hw1
  have hu2 := inBall_ptBall i2 hw2
  refine checkLeaf_param hw0 hw1 hw2 (evalTriJ1 (ptBall i0 w0) (ptBall i1 w1) (ptBall i2 w2))
    (evalGramPt (ptBall i0 w0) (ptBall i1 w1) (ptBall i2 w2))
    (aBound i0 w0) (aBound i1 w1) (aBound i2 w2)
    (ptBall i0 w0) (ptBall i1 w1) (ptBall i2 w2)
    hok hu0 hu1 hu2
    (evalTriJ1_sound hu0 hu1 hu2) (evalGramPt_sound hu0 hu1 hu2)
    ⟨(aBound_prop hw0).1, fun y hy => (aBound_prop hw0).2 y.1 hy.1⟩
    ⟨(aBound_prop hw1).1, fun y hy => (aBound_prop hw1).2 y.2.1 hy.2.1⟩
    ⟨(aBound_prop hw2).1, fun y hy => (aBound_prop hw2).2 y.2.2 hy.2.2⟩
    hH hx ho01 ho12 hgram

inductive CTree where
  | ord
  | geom
  | leaf (lam0N l1N l2N : ℕ)
  | hess (ch : CTree)
  | split (v : ℕ) (l r : CTree)

def dummyH : HMat := ⟨zeroB, zeroB, zeroB, zeroB, zeroB, zeroB⟩

def checkCTree (i0 w0 i1 w1 i2 w2 : ℕ) (H : HMat) : CTree → Bool
  | .ord => checkOrd i0 w0 i1 w1 i2 w2
  | .geom => checkGeom i0 w0 i1 w1 i2 w2
  | .leaf lam0N l1N l2N => checkLeaf i0 w0 i1 w1 i2 w2 H lam0N l1N l2N
  | .hess ch => checkCTree i0 w0 i1 w1 i2 w2 (evalFullH (boxBall i0 w0) (boxBall i1 w1) (boxBall i2 w2)) ch
  | .split v l r =>
    if v = 0 then checkCTree (2 * i0) (2 * w0) i1 w1 i2 w2 H l && checkCTree (2 * i0 + 1) (2 * w0) i1 w1 i2 w2 H r
    else if v = 1 then checkCTree i0 w0 (2 * i1) (2 * w1) i2 w2 H l && checkCTree i0 w0 (2 * i1 + 1) (2 * w1) i2 w2 H r
    else checkCTree i0 w0 i1 w1 (2 * i2) (2 * w2) H l && checkCTree i0 w0 i1 w1 (2 * i2 + 1) (2 * w2) H r

lemma checkCTree_hess_eq (i0 w0 i1 w1 i2 w2 : ℕ) (H : HMat) (ch : CTree) :
    checkCTree i0 w0 i1 w1 i2 w2 H (.hess ch) =
      checkCTree i0 w0 i1 w1 i2 w2 (evalFullH (boxBall i0 w0) (boxBall i1 w1) (boxBall i2 w2)) ch := rfl

lemma checkCTree_split_eq (i0 w0 i1 w1 i2 w2 : ℕ) (H : HMat) (v : ℕ) (l r : CTree) :
    checkCTree i0 w0 i1 w1 i2 w2 H (.split v l r) =
      (if v = 0 then checkCTree (2 * i0) (2 * w0) i1 w1 i2 w2 H l && checkCTree (2 * i0 + 1) (2 * w0) i1 w1 i2 w2 H r
       else if v = 1 then checkCTree i0 w0 (2 * i1) (2 * w1) i2 w2 H l && checkCTree i0 w0 (2 * i1 + 1) (2 * w1) i2 w2 H r
       else checkCTree i0 w0 i1 w1 (2 * i2) (2 * w2) H l && checkCTree i0 w0 i1 w1 (2 * i2 + 1) (2 * w2) H r) := rfl

attribute [local irreducible] checkOrd checkGeom checkLeaf

lemma checkCTree_sound : ∀ (t : CTree) {i0 w0 i1 w1 i2 w2 : ℕ} {H : HMat},
    0 < w0 → 0 < w1 → 0 < w2 →
    checkCTree i0 w0 i1 w1 i2 w2 H t = true →
    (∀ y, InUBox i0 w0 i1 w1 i2 w2 y → InHMat H F_j2r y) →
    ∀ {x : ℝ × ℝ × ℝ}, InUBox i0 w0 i1 w1 i2 w2 x →
    x.1 ≤ x.2.1 → x.2.1 ≤ x.2.2 → 0 ≤ gramJ2R.v x → F_j2r.v x < 0
  | .ord, _, _, _, _, _, _, _, hw0, hw1, hw2, hok, _, _, hx, ho01, ho12, _ =>
    False.elim (checkOrd_sound hw0 hw1 hw2 hok hx ho01 ho12)
  | .geom, _, _, _, _, _, _, _, hw0, hw1, hw2, hok, _, _, hx, _, _, hgr =>
    False.elim (checkGeom_sound hw0 hw1 hw2 hok hx hgr)
  | .leaf _ _ _, _, _, _, _, _, _, _, hw0, hw1, hw2, hok, hH, _, hx, ho01, ho12, hgr =>
    checkLeaf_sound hw0 hw1 hw2 hok hH hx ho01 ho12 hgr
  | .hess ch, i0, w0, i1, w1, i2, w2, H, hw0, hw1, hw2, hok, _, x, hx, ho01, ho12, hgr => by
    rw [checkCTree_hess_eq] at hok
    have hHnew : ∀ y, InUBox i0 w0 i1 w1 i2 w2 y →
        InHMat (evalFullH (boxBall i0 w0) (boxBall i1 w1) (boxBall i2 w2)) F_j2r y := fun y hy =>
      evalFullH_sound (inBall_boxBall hw0 hy.1.1 hy.1.2)
        (inBall_boxBall hw1 hy.2.1.1 hy.2.1.2) (inBall_boxBall hw2 hy.2.2.1 hy.2.2.2)
    exact checkCTree_sound ch hw0 hw1 hw2 hok hHnew hx ho01 ho12 hgr
  | .split v l r, i0, w0, i1, w1, i2, w2, H, hw0, hw1, hw2, hok, hH, x, hx, ho01, ho12, hgr => by
    rw [checkCTree_split_eq] at hok
    by_cases hv0 : v = 0
    · simp only [hv0, ↓reduceIte, Bool.and_eq_true] at hok
      have hw0' := Nat.mul_pos (by decide : 0 < 2) hw0
      rcases le_or_gt x.1 (((2 * i0 + 1 : ℕ) : ℝ) / (2 * w0)) with hle | hgt
      · exact checkCTree_sound l hw0' hw1 hw2 hok.1 (fun y hy => hH y (inUBox_split0L_sub hw0 hy))
          (inUBox_split0L hx hle) ho01 ho12 hgr
      · exact checkCTree_sound r hw0' hw1 hw2 hok.2 (fun y hy => hH y (inUBox_split0R_sub hw0 hy))
          (inUBox_split0R hx hgt.le) ho01 ho12 hgr
    · by_cases hv1 : v = 1
      · simp only [hv1, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true] at hok
        have hw1' := Nat.mul_pos (by decide : 0 < 2) hw1
        rcases le_or_gt x.2.1 (((2 * i1 + 1 : ℕ) : ℝ) / (2 * w1)) with hle | hgt
        · exact checkCTree_sound l hw0 hw1' hw2 hok.1 (fun y hy => hH y (inUBox_split1L_sub hw1 hy))
            (inUBox_split1L hx hle) ho01 ho12 hgr
        · exact checkCTree_sound r hw0 hw1' hw2 hok.2 (fun y hy => hH y (inUBox_split1R_sub hw1 hy))
            (inUBox_split1R hx hgt.le) ho01 ho12 hgr
      · simp only [hv0, hv1, ↓reduceIte, Bool.and_eq_true] at hok
        have hw2' := Nat.mul_pos (by decide : 0 < 2) hw2
        rcases le_or_gt x.2.2 (((2 * i2 + 1 : ℕ) : ℝ) / (2 * w2)) with hle | hgt
        · exact checkCTree_sound l hw0 hw1 hw2' hok.1 (fun y hy => hH y (inUBox_split2L_sub hw2 hy))
            (inUBox_split2L hx hle) ho01 ho12 hgr
        · exact checkCTree_sound r hw0 hw1 hw2' hok.2 (fun y hy => hH y (inUBox_split2R_sub hw2 hy))
            (inUBox_split2R hx hgt.le) ho01 ho12 hgr

end Sphere.Work.M633
