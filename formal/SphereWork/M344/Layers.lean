import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# M344：两层的二阶矩、单层界与水平标架

`design_form`、`layer_form`、`layers`、`scaled_bound`、`exchange`、`radii`、`bounds`
原样取自已合并的 M343 证明（`SphereProofs/M343.lean`，Runcheng Zhang），`flat_inner`
取自已合并的 M340 证明（同一作者）。坐标内积、叉积与正交标架的 Parseval 恒等式
改编自已合并的 M811 辅助文件 `SphereWork/M811/Arc.lean`、`Frame.lean`。
其余引理计算水平投影 `flat4` 的内积，并取出水平平面的一组标准正交基。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M344
open Sphere Sphere.Tasks

/-! ## 两层的二阶矩与单层界（取自 M343、M340 的证明） -/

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
      exact scaled_bound hx _ _
        (σ.injective.ne (fun he => ne (Fin.ext (congrArg (@Fin.val (4+4)) he))))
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


lemma flat_inner (Y : Points 4) (v : E) (hv : ⟪center4 Y,v⟫ = 0) (i : Fin 3) :
    ⟪flat4 Y i,v⟫ = ⟪axis4 Y i,v⟫ := by
  rw [flat4,inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]

/-! ## 坐标与正交标架（改编自 M811 的辅助文件） -/

theorem ip (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

theorem xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
theorem xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
theorem xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

/-- 叉积。 -/
def cross (u f : E) : E :=
  xyz (u 1 * f 2 - u 2 * f 1) (u 2 * f 0 - u 0 * f 2) (u 0 * f 1 - u 1 * f 0)

theorem cross_u (u f : E) : ⟪cross u f, u⟫ = 0 := by
  rw [ip]; simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]; ring

theorem cross_f (u f : E) : ⟪cross u f, f⟫ = 0 := by
  rw [ip]; simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]; ring

theorem cross_self (u f : E) (hu : ⟪u, u⟫ = 1) (hf : ⟪f, f⟫ = 1) (huf : ⟪u, f⟫ = 0) :
    ⟪cross u f, cross u f⟫ = 1 := by
  rw [ip] at hu hf huf ⊢
  simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (f 0 * f 0 + f 1 * f 1 + f 2 * f 2) * hu + hf -
    (u 0 * f 0 + u 1 * f 1 + u 2 * f 2) * huf

/-- 正交标架下的内积展开。 -/
theorem parseval (f w u : E) (hff : ⟪f, f⟫ = 1) (hww : ⟪w, w⟫ = 1) (huu : ⟪u, u⟫ = 1)
    (hfw : ⟪f, w⟫ = 0) (hfu : ⟪f, u⟫ = 0) (hwu : ⟪w, u⟫ = 0) (a b : E) :
    ⟪a, b⟫ = ⟪a, f⟫ * ⟪b, f⟫ + ⟪a, w⟫ * ⟪b, w⟫ + ⟪a, u⟫ * ⟪b, u⟫ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => ![f c, w c, u c] r
  let Mt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun c r => ![f c, w c, u c] r
  have hwf : ⟪w, f⟫ = 0 := by rw [real_inner_comm]; exact hfw
  have huf : ⟪u, f⟫ = 0 := by rw [real_inner_comm]; exact hfu
  have huw : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact hwu
  have hMM : M * Mt = 1 := by
    ext r s
    rw [ip] at hff hww huu hfw hfu hwu hwf huf huw
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, M, Mt] <;> linarith
  have hMM' : Mt * M = 1 := mul_eq_one_comm.mp hMM
  have key (c d : Fin 3) : f c * f d + w c * w d + u c * u d = if c = d then 1 else 0 := by
    have e := congrFun (congrFun hMM' c) d
    simp only [Matrix.mul_apply, Fin.sum_univ_three, M, Mt, Matrix.of_apply,
      Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at e
    linarith
  have k00 := key 0 0
  have k01 := key 0 1
  have k02 := key 0 2
  have k10 := key 1 0
  have k11 := key 1 1
  have k12 := key 1 2
  have k20 := key 2 0
  have k21 := key 2 1
  have k22 := key 2 2
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false] at k00 k01 k02 k10 k11 k12 k20 k21 k22
  rw [ip a b, ip a f, ip b f, ip a w, ip b w, ip a u, ip b u]
  linear_combination (-(a 0 * b 0)) * k00 + (-(a 0 * b 1)) * k01 + (-(a 0 * b 2)) * k02 +
    (-(a 1 * b 0)) * k10 + (-(a 1 * b 1)) * k11 + (-(a 1 * b 2)) * k12 +
    (-(a 2 * b 0)) * k20 + (-(a 2 * b 1)) * k21 + (-(a 2 * b 2)) * k22

/-! ## 水平投影 -/

theorem flat_eq (Y : Points 4) {h : ℝ} (hh : ‖center4 Y‖ ^ 2 = h) (a : Fin 3) :
    flat4 Y a = axis4 Y a - (beta4 Y a / h) • center4 Y := by
  rw [flat4, hh]

theorem flat_perp (Y : Points 4) {h : ℝ} (hh : ‖center4 Y‖ ^ 2 = h) (hp : 0 < h) (a : Fin 3) :
    ⟪center4 Y, flat4 Y a⟫ = 0 := by
  rw [flat_eq Y hh, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hh,
    div_mul_cancel₀ _ hp.ne', beta4, sub_self]

/-- 两个水平投影的内积。 -/
theorem flat_inner_flat (Y : Points 4) {h : ℝ} (hh : ‖center4 Y‖ ^ 2 = h) (hp : 0 < h)
    (a b : Fin 3) :
    ⟪flat4 Y a, flat4 Y b⟫ = ⟪axis4 Y a, axis4 Y b⟫ - beta4 Y a * beta4 Y b / h := by
  rw [flat_eq Y hh, flat_eq Y hh]
  simp only [beta4, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hh]
  rw [real_inner_comm (center4 Y) (axis4 Y a)]
  field_simp
  ring

/-! ## 水平平面的标准正交基 -/

theorem exists_perp (n : E) : ∃ p : E, ⟪p, p⟫ = 1 ∧ ⟪n, p⟫ = 0 := by
  by_cases h0 : n 0 ^ 2 + n 1 ^ 2 = 0
  · have a0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have a1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    refine ⟨xyz 1 0 0, ?_, ?_⟩
    · rw [ip]; simp only [xyz_apply0, xyz_apply1, xyz_apply2]; ring
    · rw [ip]; simp only [xyz_apply0, xyz_apply1, xyz_apply2, a0, a1]; ring
  · have hpos : 0 < n 0 ^ 2 + n 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    obtain ⟨t, ht⟩ : ∃ t, Real.sqrt (n 0 ^ 2 + n 1 ^ 2) = t := ⟨_, rfl⟩
    have ht2 : t ^ 2 = n 0 ^ 2 + n 1 ^ 2 := by rw [← ht]; exact Real.sq_sqrt hpos.le
    have ht0 : 0 < t := by rw [← ht]; exact Real.sqrt_pos.mpr hpos
    refine ⟨xyz (-n 1 / t) (n 0 / t) 0, ?_, ?_⟩
    · rw [ip]; simp only [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
      linarith
    · rw [ip]; simp only [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
      ring

/-- 与非零向量 `c` 正交的平面中存在标准正交基 `p₁, p₂`，平面内向量的内积按此展开。 -/
theorem plane_basis (c : E) (hc : 0 < ‖c‖) :
    ∃ p1 p2 : E, ⟪c, p1⟫ = 0 ∧ ⟪c, p2⟫ = 0 ∧ ⟪p1, p1⟫ = 1 ∧ ⟪p2, p2⟫ = 1 ∧
      ∀ x y : E, ⟪c, x⟫ = 0 → ⟪x, y⟫ = ⟪x, p1⟫ * ⟪y, p1⟫ + ⟪x, p2⟫ * ⟪y, p2⟫ := by
  obtain ⟨n, hn_def⟩ : ∃ n : E, ‖c‖⁻¹ • c = n := ⟨_, rfl⟩
  have hcn : c = ‖c‖ • n := by rw [← hn_def, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hn : ⟪n, n⟫ = 1 := by
    rw [← hn_def, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨p, hp, hnp⟩ := exists_perp n
  have hq := cross_self n p hn hp hnp
  refine ⟨p, cross n p, ?_, ?_, hp, hq, ?_⟩
  · rw [hcn, real_inner_smul_left, hnp, mul_zero]
  · rw [hcn, real_inner_smul_left, real_inner_comm, cross_u, mul_zero]
  · intro x y hx
    have hxn : ⟪x, n⟫ = 0 := by
      rw [← hn_def, real_inner_smul_right, real_inner_comm, hx, mul_zero]
    rw [parseval n p (cross n p) hn hp hq hnp (by rw [real_inner_comm]; exact cross_u n p)
      (by rw [real_inner_comm]; exact cross_f n p) x y, hxn, zero_mul, zero_add]

end Sphere.Work.M344
