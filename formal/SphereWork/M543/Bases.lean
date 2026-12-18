import SphereWork.M543.Contacts
import SphereWork.M543.RankM534

/-!
# M543：三个基点构型

基点都是 `inHalf M u v ψ = ring8 a b h e c s` 形式：右端 `alongCurve M (curveV M)`，
左端 `alongCurve M 0`，以及与 `antiprism M` 全等的 `inHalf M 0 0 0`。
本文件给出：`ring8` 对参数连续、编码点为 `optEight`、满秩、活跃边集合与 M534 的行集合一致。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M543
open Sphere Sphere.Tasks

/-! ## 连续性与编码点 -/

theorem xyz_eq_sum (x y z : ℝ) :
    xyz x y z = x • xyz 1 0 0 + y • xyz 0 1 0 + z • xyz 0 0 1 := by
  apply PiLp.ext; intro k
  fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]

theorem continuous_xyz {α : Type*} [TopologicalSpace α] {f g h : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun p => xyz (f p) (g p) (h p)) := by
  have e : (fun p => xyz (f p) (g p) (h p)) =
      fun p => f p • xyz 1 0 0 + g p • xyz 0 1 0 + h p • xyz 0 0 1 :=
    funext fun p => xyz_eq_sum _ _ _
  rw [e]
  fun_prop

theorem ring8_continuous :
    Continuous (fun p : P4 => ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) := by
  have c1 := cont_hA; have c2 := cont_hB; have c3 := cont_hH; have c4 := cont_hE
  have c5 := cont_hC; have c6 := cont_hS
  have r1 : Continuous fun p => R (hA p) := cont_R.comp cont_hA
  have r2 : Continuous fun p => R (hB p) := cont_R.comp cont_hB
  have r3 : Continuous fun p => R (hH p) := cont_R.comp cont_hH
  have r4 : Continuous fun p => R (hE p) := cont_R.comp cont_hE
  have k0 : Continuous fun _ : P4 => (0 : ℝ) := continuous_const
  refine continuous_pi fun i => ?_
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact continuous_xyz r1 k0 c1
  · exact continuous_xyz (r2.mul c5) (r2.mul c6) c2.neg
  · exact continuous_xyz k0 r3 c3
  · exact continuous_xyz (r4.mul c6).neg (r4.mul c5) c4.neg
  · exact continuous_xyz r1.neg k0 c1
  · exact continuous_xyz (r2.mul c5).neg (r2.mul c6).neg c2.neg
  · exact continuous_xyz k0 r3.neg c3
  · exact continuous_xyz (r4.mul c6) (r4.mul c5).neg c4.neg

theorem inHalf_continuous :
    Continuous (fun p : P4 => inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h : (fun p : P4 => inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p => ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := funext inHalf_hgt
  rw [h]
  exact ring8_continuous

theorem inHalf_base : inHalf codeQ 0 0 0 = optEight := by
  funext j
  fin_cases j <;> simp [inHalf, optEight] <;> congr 1 <;> ring

/-! ## 满秩 -/

theorem fullRank_ring8 {a b h e c s : ℝ} (hG : Good a b h e c s) :
    FullRank (ring8 a b h e c s) := by
  unfold FullRank
  set X := ring8 a b h e c s with hX
  have hmem (k : Fin 8) : X k ∈ Submodule.span ℝ (Set.range X) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hRa := hG.Ra; have hRh := hG.Rh; have ha := hG.pa
  have ex : xyz 1 0 0 ∈ Submodule.span ℝ (Set.range X) := by
    have e : xyz 1 0 0 = (1 / (2 * R a)) • (X 0 - X 4) := by
      rw [hX, ring8_0, ring8_4]
      apply PiLp.ext; intro k
      fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 0) (hmem 4))
  have ez : xyz 0 0 1 ∈ Submodule.span ℝ (Set.range X) := by
    have e : xyz 0 0 1 = (1 / (2 * a)) • (X 0 + X 4) := by
      rw [hX, ring8_0, ring8_4]
      apply PiLp.ext; intro k
      fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 0) (hmem 4))
  have ey : xyz 0 1 0 ∈ Submodule.span ℝ (Set.range X) := by
    have e : xyz 0 1 0 = (1 / R h) • (X 2 - h • xyz 0 0 1) := by
      rw [hX, ring8_2]
      apply PiLp.ext; intro k
      fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 2) (Submodule.smul_mem _ _ ez))
  rw [Submodule.eq_top_iff']
  intro v
  rw [xyz_eta v, xyz_eq_sum]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ex)
    (Submodule.smul_mem _ _ ey)) (Submodule.smul_mem _ _ ez)

/-! ## 比较 -/

theorem R_lt_R {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ^ 2 < 1) : R y < R x := by
  unfold R
  apply Real.sqrt_lt_sqrt (by nlinarith)
  nlinarith

/-- 跨环正号项对第一个高度严格递减。 -/
theorem Qp_lt {x y j c : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ^ 2 < 1) (hj : 0 < j)
    (hc : 0 ≤ c) : Qp y j c < Qp x j c := by
  unfold Qp
  have h1 := R_lt_R hx.le hxy hy
  have h2 : 0 ≤ R j := R_nonneg j
  have h3 : R y * R j * c ≤ R x * R j * c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1.le h2) hc
  nlinarith

/-- 左端曲线点下层高度小于 `√M`。 -/
theorem cd_lt_sqrt {M : ℝ} (hM : codeQ < M) : cd M 0 < Real.sqrt M := by
  have hq := q_pos
  have hM0 : 0 < M := lt_trans hq hM
  have hsM := Real.sq_sqrt hM0.le
  have hs0 := Real.sqrt_pos.mpr hM0
  have hb : cb M 0 = Real.sqrt M := cb_zero M
  have he : ce M 0 = Real.sqrt M := ce_zero M
  have hk : ck M 0 = 2 * M * Real.sqrt M / (1 + M) := by
    rw [ck, hb, he]; ring
  have hkpos : 0 < ck M 0 := by rw [hk]; positivity
  unfold cd
  rw [sub_lt_iff_lt_add, add_comm]
  apply Real.sqrt_lt' (by positivity) |>.mpr
  rw [cr, hb, he, hk]
  have hpoly : 0 < 7 * M ^ 2 + 2 * M - 1 := by nlinarith [q_poly]
  rw [show (2 * M * Real.sqrt M / (1 + M) + Real.sqrt M) ^ 2 =
    (2 * M * Real.sqrt M / (1 + M)) ^ 2 + 4 * M ^ 2 / (1 + M) + M by
      field_simp
      ring_nf
      rw [show Real.sqrt M ^ 2 = M from hsM]
      ring]
  have hden : 0 < 1 + M := by linarith
  rw [hsM]
  have : 1 - 3 * M < 4 * M ^ 2 / (1 + M) := by
    rw [lt_div_iff₀ hden]; nlinarith
  linarith

/-! ## 活跃边 -/

section act
variable {a b h e c s M : ℝ}

set_option hygiene false in
macro "pair_cases" : tactic => `(tactic|
  (rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
   rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))

/-- 行集合中的边都活跃（左端两条近端边）。 -/
theorem actS_B (hG : Good a b h e c s) (hah : a * h = M) (hbe : b * e = M)
    (h2 : Qp h b s = M) (h3 : Qp h e c = M) :
    ∀ q ∈ Srows {1, 2, 5, 6}, q.1 ≠ q.2 ∧ ⟪ring8 a b h e c s q.1, ring8 a b h e c s q.2⟫ = M := by
  rintro ⟨i, j⟩ hq
  simp only [Srows, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rw [hG.ip]
  pair_cases <;> simp at hq <;> simp [tab, hah, hbe, h2, h3]

/-- 行集合中的边都活跃（右端三条近端边）。 -/
theorem actS_A (hG : Good a b h e c s) (hah : a * h = M) (hbe : b * e = M)
    (h2 : Qp h b s = M) (h3 : Qp h e c = M) (h4 : Qp a e s = M) :
    ∀ q ∈ Srows {1, 2, 3, 5, 6, 7},
      q.1 ≠ q.2 ∧ ⟪ring8 a b h e c s q.1, ring8 a b h e c s q.2⟫ = M := by
  rintro ⟨i, j⟩ hq
  simp only [Srows, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rw [hG.ip]
  pair_cases <;> simp at hq <;> simp [tab, hah, hbe, h2, h3, h4]

/-- 行集合中的边都活跃（只有步距二）。 -/
theorem actS_C (hG : Good a b h e c s) (hah : a * h = M) (hbe : b * e = M) :
    ∀ q ∈ Srows ∅, q.1 ≠ q.2 ∧ ⟪ring8 a b h e c s q.1, ring8 a b h e c s q.2⟫ = M := by
  rintro ⟨i, j⟩ hq
  simp only [Srows, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and, or_false] at hq
  rw [hG.ip]
  pair_cases <;> simp at hq <;> simp [tab, hah, hbe]

/-- 活跃边都在行集合中（左端）。 -/
theorem actA_B (hG : Good a b h e c s) (hM : 0 < M)
    (h1 : Qp a b c < M) (h4 : Qp a e s < M) :
    ∀ p : Fin 8 × Fin 8, p.1 < p.2 → ⟪ring8 a b h e c s p.1, ring8 a b h e c s p.2⟫ = M →
      p ∈ Srows {1, 2, 5, 6} ∨ p.swap ∈ Srows {1, 2, 5, 6} := by
  rintro ⟨i, j⟩ hij he
  rw [hG.ip] at he
  simp only [Srows, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.swap]
  have := hG.m1; have := hG.m2; have := hG.m3; have := hG.m4
  have := hG.ua; have := hG.ub; have := hG.uh; have := hG.ue
  pair_cases <;> simp at hij ⊢ <;> simp [tab] at he <;> linarith

/-- 活跃边都在行集合中（反棱柱）。 -/
theorem actA_C (hG : Good a b h e c s) (hM : 0 < M)
    (h1 : Qp a b c < M) (h2 : Qp h b s < M) (h3 : Qp h e c < M) (h4 : Qp a e s < M) :
    ∀ p : Fin 8 × Fin 8, p.1 < p.2 → ⟪ring8 a b h e c s p.1, ring8 a b h e c s p.2⟫ = M →
      p ∈ Srows ∅ ∨ p.swap ∈ Srows ∅ := by
  rintro ⟨i, j⟩ hij he
  rw [hG.ip] at he
  simp only [Srows, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and, or_false, Prod.swap]
  have := hG.m1; have := hG.m2; have := hG.m3; have := hG.m4
  have := hG.ua; have := hG.ub; have := hG.uh; have := hG.ue
  pair_cases <;> simp at hij ⊢ <;> simp [tab] at he <;> linarith

end act

end Sphere.Work.M543
