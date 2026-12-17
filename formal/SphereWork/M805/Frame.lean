import SphereWork.M805.Ref

/-!
# M805：标架、全等与反射

叉积、正交标架的 Parseval 恒等式和单位法向量的存在改编自已合并的 M811 辅助文件；
`congr_of_coords` 把"八个点在某正交标架下的坐标与代表相同"经 M101 化为全等；
反射的基本性质与 M804 的写法相同。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M805
open Sphere Sphere.Tasks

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

/-- 单位向量 `u` 补成正交标架 `(p, cross u p, u)`。 -/
theorem frame_of (u : E) (hu : ⟪u, u⟫ = 1) :
    ∃ p q : E, ⟪p, p⟫ = 1 ∧ ⟪q, q⟫ = 1 ∧ ⟪p, q⟫ = 0 ∧ ⟪p, u⟫ = 0 ∧ ⟪q, u⟫ = 0 := by
  obtain ⟨p, hp, hup⟩ := exists_perp u
  refine ⟨p, cross u p, hp, cross_self u p hu hp hup, ?_, ?_, cross_u u p⟩
  · rw [real_inner_comm]; exact cross_f u p
  · rw [real_inner_comm]; exact hup

/-! ## 由坐标得到全等 -/

theorem congr_of_coords (hM101 : M101) (X : Points 8) (G : Fin 8 → Fin 8)
    (hG : Function.Injective G) (F0 F1 F2 : E) (h00 : ⟪F0, F0⟫ = 1) (h11 : ⟪F1, F1⟫ = 1)
    (h22 : ⟪F2, F2⟫ = 1) (h01 : ⟪F0, F1⟫ = 0) (h02 : ⟪F0, F2⟫ = 0) (h12 : ⟪F1, F2⟫ = 0)
    (hc : ∀ j, ⟪X (G j), F0⟫ = ref8 j 0 ∧ ⟪X (G j), F1⟫ = ref8 j 1 ∧
      ⟪X (G j), F2⟫ = ref8 j 2) :
    shape X = shape ref8 := by
  have hbij := (Finite.injective_iff_bijective).mp hG
  have key : ∀ i j, ⟪ref8 i, ref8 j⟫ = ⟪X (Equiv.ofBijective G hbij i),
      X (Equiv.ofBijective G hbij j)⟫ := by
    intro i j
    simp only [Equiv.ofBijective_apply]
    rw [parseval F0 F1 F2 h00 h11 h22 h01 h02 h12 (X (G i)) (X (G j))]
    obtain ⟨a0, a1, a2⟩ := hc i
    obtain ⟨b0, b1, b2⟩ := hc j
    rw [a0, a1, a2, b0, b1, b2, ip]
  exact ((hM101 8 ref8 X).1.mpr ⟨Equiv.ofBijective G hbij, key⟩).symm

/-- 坐标与代表逐点相同时，下标映射的单射性自动成立。 -/
theorem congr_of_coords' (hM101 : M101) (X : Points 8) (G : Fin 8 → Fin 8)
    (F0 F1 F2 : E) (h00 : ⟪F0, F0⟫ = 1) (h11 : ⟪F1, F1⟫ = 1)
    (h22 : ⟪F2, F2⟫ = 1) (h01 : ⟪F0, F1⟫ = 0) (h02 : ⟪F0, F2⟫ = 0) (h12 : ⟪F1, F2⟫ = 0)
    (hc : ∀ j, ⟪X (G j), F0⟫ = ref8 j 0 ∧ ⟪X (G j), F1⟫ = ref8 j 1 ∧
      ⟪X (G j), F2⟫ = ref8 j 2) :
    shape X = shape ref8 := by
  refine congr_of_coords hM101 X G ?_ F0 F1 F2 h00 h11 h22 h01 h02 h12 hc
  intro i j hij
  apply ref_injective
  obtain ⟨a0, a1, a2⟩ := hc i
  obtain ⟨b0, b1, b2⟩ := hc j
  rw [hij] at a0 a1 a2
  rw [xyz_eta (ref8 i), xyz_eta (ref8 j), ← a0, ← a1, ← a2, ← b0, ← b1, ← b2]

/-- 八个不同的点不能全落在少于八个元素的有限集中。 -/
theorem exists_avoid {Y : Points 8} (hY : Function.Injective Y) (T : Finset E)
    (hT : T.card < 8) : ∃ i, Y i ∉ T := by
  classical
  by_contra h
  push Not at h
  have hsub : Finset.univ.image Y ⊆ T := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact h i
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hY, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-! ## 对合与配对 -/

theorem maxLe_of_ne {X : Points 8} {q : ℝ} (hX : MaxLe X q) {i j : Fin 8} (hij : i ≠ j) :
    ⟪X i, X j⟫ ≤ q := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hX i j h
  · rw [real_inner_comm]; exact hX j i h

theorem index_of_preserves (X : Points 8) (g : E → E) (hp : Preserves X g) :
    ∃ τ : Fin 8 → Fin 8, ∀ i, X (τ i) = g (X i) := by
  have hmem (i : Fin 8) : ∃ j, X j = g (X i) := by
    have : g (X i) ∈ Set.range X := by rw [← hp]; exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    exact this
  choose τ hτ using hmem
  exact ⟨τ, hτ⟩

theorem invol_of {X : Points 8} (hX : Function.Injective X) {g : E → E}
    (hg : ∀ x, g (g x) = x) {τ : Fin 8 → Fin 8} (hτ : ∀ i, X (τ i) = g (X i)) :
    Function.Involutive τ := by
  intro i
  apply hX
  rw [hτ, hτ, hg]


/-! ## 反射 -/

theorem refl_inner_u (u x : E) (hu : ⟪u, u⟫ = 1) : ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
  rw [reflection, inner_sub_left, real_inner_smul_left, hu]; ring

theorem refl_inner_perp (u x y : E) (hy : ⟪u, y⟫ = 0) : ⟪reflection u x, y⟫ = ⟪x, y⟫ := by
  rw [reflection, inner_sub_left, real_inner_smul_left, hy]; ring

theorem refl_invol (u : E) (hu : ⟪u, u⟫ = 1) (x : E) : reflection u (reflection u x) = x := by
  have h := refl_inner_u u x hu
  conv_lhs => rw [reflection, h]
  rw [reflection]
  simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem refl_fix_iff (u x : E) (hu : ⟪u, u⟫ = 1) : reflection u x = x ↔ ⟪x, u⟫ = 0 := by
  constructor
  · intro h
    have := refl_inner_u u x hu
    rw [h] at this
    linarith
  · intro h
    rw [reflection, h, mul_zero, zero_smul, sub_zero]

end Sphere.Work.M805
