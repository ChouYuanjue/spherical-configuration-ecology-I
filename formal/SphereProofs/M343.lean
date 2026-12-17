import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M343Aux

lemma design_form {n : ℕ} (X : Points n)
    (hd : ∀ a b : Fin 3, (∑ i, X i a * X i b) = if a = b then (n : ℝ)/3 else 0)
    (u v : E) :
    ∑ i, ⟪X i,u⟫ * ⟪X i,v⟫ = (n:ℝ)/3 * ⟪u,v⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have ht (b : Fin 3) :
      ∑ i, X i a * u a * (X i b * v b) =
        (if a = b then (n:ℝ)/3 else 0) * (u a * v b) := by
    rw [← hd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp [ht,ite_mul]

lemma layer_form (hM307 : M307) (Y : Points 4) (hr : ∀ i, ‖Y i‖ = Real.sqrt 3)
    (u v : E) :
    ∑ i, ⟪Y i,u⟫ * ⟪Y i,v⟫ = 4 * (⟪center4 Y,u⟫ * ⟪center4 Y,v⟫ +
      ∑ i, ⟪axis4 Y i,u⟫ * ⟪axis4 Y i,v⟫) := by
  have h := (hM307 Y _ hr).1
  simp only [Fin.sum_univ_four,h,inner_add_left,real_inner_smul_left,Fin.sum_univ_three]
  norm_num [signs4]
  ring

lemma layers (hM307 : M307) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hx : capped8 X) (hl : normalizedFour X Y Z h) (u v : E) :
    2 * (⟪center4 Y,u⟫ * ⟪center4 Y,v⟫) +
      (∑ i, ⟪axis4 Y i,u⟫ * ⟪axis4 Y i,v⟫) +
      (∑ i, ⟪axis4 Z i,u⟫ * ⟪axis4 Z i,v⟫) = 2 * ⟪u,v⟫ := by
  obtain ⟨⟨σ,hy,hz⟩,_,hc⟩ := hl
  have hunit i : ‖Real.sqrt 3 • X i‖ = Real.sqrt 3 := by
    rw [norm_smul,hx.1.1.2,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_one]
  have hd : ∑ i, ⟪Real.sqrt 3 • X (σ i),u⟫ * ⟪Real.sqrt 3 • X (σ i),v⟫ = 8 * ⟪u,v⟫ := by
    rw [Equiv.sum_comp σ (fun i => ⟪Real.sqrt 3 • X i,u⟫ * ⟪Real.sqrt 3 • X i,v⟫)]
    have hh i : ⟪Real.sqrt 3 • X i,u⟫ * ⟪Real.sqrt 3 • X i,v⟫ =
        3 * (⟪X i,u⟫ * ⟪X i,v⟫) := by
      rw [real_inner_smul_left,real_inner_smul_left,mul_mul_mul_comm,
        Real.mul_self_sqrt (by norm_num)]
    simp_rw [hh]
    rw [← Finset.mul_sum,design_form X hx.1.2.2]
    norm_num
    ring
  rw [Fin.sum_univ_add (a := 4) (b := 4)] at hd
  simp_rw [← hy,← hz] at hd
  rw [layer_form hM307 Y (fun i => hy i ▸ hunit _) u v,
    layer_form hM307 Z (fun i => hz i ▸ hunit _) u v,hc,
    inner_neg_left,inner_neg_left] at hd
  linarith

lemma scaled_bound {X : Points 8} (hx : capped8 X) (i j : Fin 8) (h : i ≠ j) :
    ⟪Real.sqrt 3 • X i,Real.sqrt 3 • X j⟫ ≤ 1 := by
  have hb : ⟪X i,X j⟫ ≤ 1/3 := by
    rcases lt_or_gt_of_ne h with hh | hh
    · exact hx.2 i j hh
    · rw [real_inner_comm]; exact hx.2 j i hh
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,Real.mul_self_sqrt (by norm_num)]
  linarith

lemma exchange {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : normalizedFour X Y Z h) : normalizedFour X Z Y h := by
  obtain ⟨⟨σ,hy,hz⟩,hh,hc⟩ := hl
  let ρ : Equiv.Perm (Fin 8) :=
    (finSumFinEquiv (m := 4) (n := 4)).symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine ⟨⟨ρ.trans σ,?_,?_⟩,by rwa [hc,norm_neg],by rw [hc,neg_neg]⟩
  · intro i
    dsimp only [ρ,Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact hz i
  · intro i
    dsimp only [ρ,Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact hy i

lemma mixed_bound {a b c : ℝ} (h : a^2+b^2+c^2 ≤ 0.02) (x y z : ℝ) :
    -2 * (a*x*y + b*y*z + c*x*z) ≤ 0.17 * (x^2+y^2+z^2) := by
  have hs : 3*((x*y)^2+(y*z)^2+(x*z)^2) ≤ (x^2+y^2+z^2)^2 := by
    linarith [sq_nonneg (x^2-y^2),sq_nonneg (x^2-z^2),sq_nonneg (y^2-z^2)]
  have ht : (a*x*y + b*y*z + c*x*z)^2 ≤
      (a^2+b^2+c^2)*((x*y)^2+(y*z)^2+(x*z)^2) := by
    linarith [sq_nonneg (a*y*z-b*x*y),sq_nonneg (a*x*z-c*x*y),sq_nonneg (b*x*z-c*y*z)]
  have hq := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (x*y)^2+(y*z)^2+(x*z)^2)
  have hk : (-2 * (a*x*y + b*y*z + c*x*z))^2 ≤
      (0.17 * (x^2+y^2+z^2))^2 := by
    linarith [sq_nonneg (x^2+y^2+z^2)]
  exact le_of_sq_le_sq hk (by positivity)

lemma dual_bound {u v w : E} {a b c : ℝ}
    (hu : ‖u‖^2 ≤ 1.01) (hv : ‖v‖^2 ≤ 1.01) (hw : ‖w‖^2 ≤ 1.01)
    (ha : ⟪u,v⟫ = -a) (hb : ⟪v,w⟫ = -b) (hc : ⟪u,w⟫ = -c)
    (hs : a^2+b^2+c^2 ≤ 0.02) (p : E) :
    ⟪u,p⟫^2 + ⟪v,p⟫^2 + ⟪w,p⟫^2 ≤ 1.18 * ‖p‖^2 := by
  let x := ⟪u,p⟫
  let y := ⟪v,p⟫
  let z := ⟪w,p⟫
  have ht := sq_nonneg ‖x • u + y • v + z • w - (1.18:ℝ) • p‖
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,ha,hb,hc] at ht
  have h1 := mixed_bound hs x y z
  have h2 := mul_le_mul_of_nonneg_left hu (sq_nonneg x)
  have h3 := mul_le_mul_of_nonneg_left hv (sq_nonneg y)
  have h4 := mul_le_mul_of_nonneg_left hw (sq_nonneg z)
  dsimp [x,y,z] at *
  linarith

lemma bootstrap {d W B z : ℝ} (hd : 0 < d) (hm : d ≤ 0.01) (hz : 0 ≤ z)
    (hzW : z ≤ W) (hW : W ≤ 0.67) (hw : W ≤ 2*d+z) (hB : B ≤ 0.02)
    (he : B ≤ (d+W)^2/4) (ht : (0.82-z)*z ≤ 1.31*B) :
    W ≤ 2.1*d ∧ B ≤ 2.41*d^2 ∧ z ≤ 3.9*d^2 := by
  have h1 : z ≤ 0.175 := by linarith [mul_nonneg (sub_nonneg.mpr (hzW.trans hW)) hz]
  have h2 : z ≤ 0.041 := by linarith [mul_nonneg (sub_nonneg.mpr h1) hz]
  have h3 : z ≤ 0.1*d := by
    have h4 : 0 ≤ d+W := by linarith
    have h5 : 0 ≤ 0.071-(d+W) := by linarith
    linarith [mul_nonneg h4 h5,mul_nonneg (sub_nonneg.mpr h2) hz]
  have h6 : W ≤ 2.1*d := by linarith
  have h7 : B ≤ 2.41*d^2 := by
    have h8 : 0 ≤ d+W := by linarith
    have h9 : 0 ≤ 3.1*d - (d+W) := by linarith
    linarith [mul_nonneg h8 h9,mul_nonneg hd.le h9,sq_nonneg d]
  refine ⟨h6,h7,?_⟩
  have h10 : 0 ≤ 0.001-z := by linarith
  linarith [mul_nonneg h10 hz,sq_nonneg d]

lemma radii {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hx : capped8 X) (hl : normalizedFour X Y Z h) (i : Fin 4) :
    ‖Y i‖ = Real.sqrt 3 := by
  obtain ⟨⟨σ,hy,_⟩,_,_⟩ := hl
  rw [hy,norm_smul,hx.1.1.2,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_one]

lemma bounds (hM307 : M307) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hx : capped8 X) (hl : normalizedFour X Y Z h) :
    aLen Y 0 + aLen Y 1 + aLen Y 2 = 3-h ∧
    (∀ i, aLen Y i + 2*|beta4 Y i| ≤ 2-h) ∧ betaSum Y ≤ 2*(1-h)*h := by
  obtain ⟨_,hn,_,hp,_⟩ := hM307 Y _ (radii hx hl)
  have hh := hl.2.1
  have hc := hl.2.2
  rw [hh,Fin.sum_univ_three,Real.sq_sqrt (by norm_num)] at hn
  refine ⟨by unfold aLen; linarith,?_,?_⟩
  · have hedge i j (ne : i ≠ j) : dGram Y i j ≤ 1 := by
      obtain ⟨⟨σ,hy,_⟩,_,_⟩ := hl
      rw [dGram,hy,hy]
      exact scaled_bound hx _ _ (σ.injective.ne (fun he => ne (Fin.ext (congrArg (@Fin.val (4+4)) he))))
    have rows (a : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
        ∃ i j, i ≠ j ∧ signs4 i a = s ∧ signs4 j a = s := by
      fin_cases a <;> rcases hs with rfl|rfl
      · exact ⟨0,1,by decide,rfl,rfl⟩
      · exact ⟨2,3,by decide,rfl,rfl⟩
      · exact ⟨0,2,by decide,rfl,rfl⟩
      · exact ⟨1,3,by decide,rfl,rfl⟩
      · exact ⟨0,3,by decide,rfl,rfl⟩
      · exact ⟨1,2,by decide,rfl,rfl⟩
    intro i
    have get (s : ℝ) (hs : s = 1 ∨ s = -1) :
        aLen Y i + 2 * (s * beta4 Y i) ≤ 2-h := by
      obtain ⟨j,k,ne,hj,hk⟩ := rows i s hs
      have he := hedge j k ne
      rw [hp j k i ne (hj.trans hk.symm),hj,norm_add_sq_real,hh,real_inner_smul_right,
        norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)] at he
      unfold aLen beta4
      rcases hs with rfl|rfl <;> linarith
    rcases le_total 0 (beta4 Y i) with ht|ht
    · simpa [abs_of_nonneg ht] using get 1 (Or.inl rfl)
    · simpa [abs_of_nonpos ht] using get (-1) (Or.inr rfl)
  · have hv := layers hM307 hx hl (center4 Y) (center4 Y)
    rw [real_inner_self_eq_norm_sq,hh] at hv
    have he : ∑ i, ⟪axis4 Y i,center4 Y⟫ * ⟪axis4 Y i,center4 Y⟫ = betaSum Y := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [beta4,real_inner_comm,sq]
    rw [he] at hv
    have hz : 0 ≤ ∑ i, ⟪axis4 Z i,center4 Y⟫ * ⟪axis4 Z i,center4 Y⟫ :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith

lemma proj_bound {a b c h d : ℝ} (ha : a^2 ≤ 2*d*h) (hd : d ≤ 0.01) (hh : 0.99 ≤ h) :
    (-c - a/h*b)^2 + (-b-a/h*c)^2 ≤ 1.31 * (b^2+c^2) := by
  have hp : 0 < h := by linarith
  have hl : (a/h)^2 ≤ 0.0204 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hd hp.le,
      mul_le_mul_of_nonneg_right hh hp.le]
  have hpos : 0 ≤ 0.144 - a/h := by nlinarith [sq_nonneg (a/h-0.144)]
  have hneg : 0 ≤ 0.144 + a/h := by nlinarith [sq_nonneg (a/h+0.144)]
  linarith [mul_nonneg hpos (sq_nonneg (b+c)),mul_nonneg hneg (sq_nonneg (b-c)),
    mul_le_mul_of_nonneg_right hl (add_nonneg (sq_nonneg b) (sq_nonneg c)),
    sq_nonneg b,sq_nonneg c]

lemma one_layer (hM307 : M307) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hx : capped8 X) (hl : normalizedFour X Y Z h) (hy : sorted4 Y)
    (hd : 0 < 1-h) (hm : 1-h ≤ 1/100) :
    aLen Y 2 ≤ 2.1*(1-h) ∧ beta4 Y 0 ^ 2 + beta4 Y 1 ^ 2 ≤ 2.41*(1-h)^2 ∧
      ‖flat4 Y 2‖^2 ≤ 3.9*(1-h)^2 := by
  let d := 1-h
  let a := beta4 Y 2
  let b := beta4 Y 0
  let c := beta4 Y 1
  let W := aLen Y 2
  let p := flat4 Y 2
  let z := ‖p‖^2
  have hp : 0 < h := by linarith
  have hh : 0.99 ≤ h := by linarith
  obtain ⟨hs,he,ht⟩ := bounds hM307 hx hl
  rw [betaSum,Fin.sum_univ_three] at ht
  change b^2+c^2+a^2 ≤ 2*d*h at ht
  have hdh : 2*d*h ≤ 0.02 := by unfold d; linarith [sq_nonneg (1-h)]
  have ha : a^2 ≤ 2*d*h := by linarith [sq_nonneg b,sq_nonneg c]
  have hB : b^2+c^2 ≤ 0.02 := by linarith [sq_nonneg a]
  have hW : W ≤ 0.67 := by
    unfold W
    linarith [hy.1 (show (0 : Fin 3) ≤ 2 by decide),hy.1 (show (1 : Fin 3) ≤ 2 by decide)]
  have hb : b^2+c^2 ≤ (d+W)^2/4 := by
    have h0 : 2*(|b|+|c|) ≤ d+W := by
      unfold b c d W
      linarith [he 0,he 1]
    have h1 := mul_self_le_mul_self (by positivity) h0
    have h2 := mul_nonneg (abs_nonneg b) (abs_nonneg c)
    linarith [sq_abs b,sq_abs c]
  have ph : ⟪center4 Y,p⟫ = 0 := by
    rw [show p = axis4 Y 2 - (a/h) • center4 Y by rw [show h = _ from hl.2.1.symm]; rfl,
      inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hl.2.1,
      div_mul_cancel₀ _ hp.ne']
    exact sub_self _
  have p2 : ⟪axis4 Y 2,p⟫ = z := by
    change _ = ‖p‖^2
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs =>
      lhs
      unfold p flat4
    rw [inner_sub_left,real_inner_smul_left,ph,mul_zero,sub_zero]
  have pW : z = W - a^2/h := by
    rw [← p2]
    have pe : p = axis4 Y 2 - (a/h) • center4 Y := by unfold p flat4; rw [hl.2.1]
    rw [pe,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_comm (center4 Y) (axis4 Y 2)]
    change W - (a/h)*a = _
    ring
  have hzW : z ≤ W := pW.le.trans (sub_le_self _ (by positivity))
  have hw : W ≤ 2*d+z := by linarith [(div_le_iff₀ hp).mpr ha]
  have hyc := (hM307 Y _ (radii hx hl)).2.2.1
  have proj (i j : Fin 3) (hi : i ≠ j) (hj : j ≠ 2) (hk : 2 ≠ i) :
      ⟪axis4 Y j,p⟫ = -beta4 Y i - a/h*beta4 Y j := by
    unfold p flat4
    rw [hl.2.1,inner_sub_right,real_inner_smul_right,hyc i j 2 hi hj hk,
      real_inner_comm (center4 Y) (axis4 Y j)]
    rfl
  -- Use the other layer to bound the frame operator, without dividing by
  -- a minor of a potentially singular projected matrix.
  have hz : ∑ i, ⟪axis4 Z i,p⟫ * ⟪axis4 Z i,p⟫ ≤ 1.18*z := by
    obtain ⟨_,hze,hzt⟩ := bounds hM307 hx (exchange hl)
    have hzi i : ‖axis4 Z i‖^2 ≤ 1.01 := by
      change aLen Z i ≤ _
      linarith [hze i,abs_nonneg (beta4 Z i)]
    have hzc := (hM307 Z _ (radii hx (exchange hl))).2.2.1
    rw [Fin.sum_univ_three,← sq,← sq,← sq]
    apply dual_bound (hzi 0) (hzi 1) (hzi 2)
      (hzc 2 0 1 (by decide) (by decide) (by decide))
      (hzc 0 1 2 (by decide) (by decide) (by decide))
      (hzc 1 0 2 (by decide) (by decide) (by decide))
    rw [betaSum,Fin.sum_univ_three] at hzt
    unfold beta4 at hzt
    unfold d at hdh
    linarith
  have hframe := layers hM307 hx hl p p
  rw [ph,real_inner_self_eq_norm_sq,Fin.sum_univ_three,p2,
    proj 1 0 (by decide) (by decide) (by decide),
    proj 0 1 (by decide) (by decide) (by decide)] at hframe
  have hpj := proj_bound (b := b) (c := c) ha (by unfold d; linarith) hh
  have ht' : (0.82-z)*z ≤ 1.31*(b^2+c^2) := by
    unfold b c z at *
    linarith only [hframe,hpj,hz]
  exact bootstrap hd (by linarith) (sq_nonneg _) hzW hW hw hB hb ht'

end M343Aux

open M343Aux in
theorem verifiedM343 (hM307 : M307) : M343 := by
  intro X Y Z h H
  obtain ⟨hx,hl,hy,hz,hd,hm⟩ := H
  obtain ⟨h1,h2,h3⟩ := one_layer hM307 hx hl hy hd hm
  have h4 := (one_layer hM307 hx (exchange hl) hz hd hm).2.2
  exact ⟨h1,h2,by linarith⟩

end Sphere.Proofs
