import SphereTasks.Part1A
import SphereWork.M815.Design
import SphereWork.M815.Plane

/-!
# M811：从镜面与二设计条件读出设计弧参数

取镜面法向 `u` 和唯一固定点 `f`，令 `w = u × f`，得到正交标架。镜面把其余六点两两配对，
法向坐标为正的三点给出三组水平投影。二设计条件在标架中化为这三组投影的和与二阶矩，
标准化后交给平面上的分类，得到设计弧参数、重标号和关于 `w` 方向的反射符号。
最后在标架坐标中逐点比较，内积表与设计弧相同，由 M101 得到全等。
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Classical

namespace Sphere.Work.M815
open Sphere Sphere.Tasks

/-! ## 正交标架 -/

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

/-! ## 反射 -/

theorem inner_uu {u : E} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]; norm_num

theorem refl_fix_iff {u : E} (hu : ‖u‖ = 1) (x : E) : reflection u x = x ↔ ⟪x, u⟫ = 0 := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  rw [reflection, sub_eq_self, smul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact (hu0 h).elim
  · intro h; left; rw [h]; ring

theorem refl_inner {u : E} (x y : E) (hy : ⟪y, u⟫ = 0) :
    ⟪reflection u x, y⟫ = ⟪x, y⟫ := by
  rw [reflection, inner_sub_left, real_inner_smul_left, real_inner_comm y u, hy]; ring

theorem refl_inner_u {u : E} (hu : ‖u‖ = 1) (x : E) : ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
  rw [reflection, inner_sub_left, real_inner_smul_left, inner_uu hu]; ring

theorem refl_refl {u : E} (hu : ‖u‖ = 1) (x : E) : reflection u (reflection u x) = x := by
  have h := refl_inner_u hu x
  calc reflection u (reflection u x)
      = reflection u x - (2 * ⟪reflection u x, u⟫) • u := rfl
    _ = reflection u x + (2 * ⟪x, u⟫) • u := by
        rw [h, mul_neg, neg_smul, sub_neg_eq_add]
    _ = x := by rw [reflection, sub_add_cancel]

/-! ## 七个标号的排列 -/

/-- 按「固定点，然后三对」排列七个标号。 -/
def ρ (i0 : Fin 7) (pr : Fin 7 → Fin 7) (e : Fin 3 → Fin 7) : Fin 7 → Fin 7 :=
  ![i0, e 0, pr (e 0), e 1, pr (e 1), e 2, pr (e 2)]

section
variable (i0 : Fin 7) (pr : Fin 7 → Fin 7) (e : Fin 3 → Fin 7)

theorem ρ0 : ρ i0 pr e 0 = i0 := rfl
theorem ρ1 : ρ i0 pr e 1 = e 0 := rfl
theorem ρ2 : ρ i0 pr e 2 = pr (e 0) := rfl
theorem ρ3 : ρ i0 pr e 3 = e 1 := rfl
theorem ρ4 : ρ i0 pr e 4 = pr (e 1) := rfl
theorem ρ5 : ρ i0 pr e 5 = e 2 := rfl
theorem ρ6 : ρ i0 pr e 6 = pr (e 2) := rfl
end

theorem ρ_injective {i0 : Fin 7} {pr : Fin 7 → Fin 7} {e : Fin 3 → Fin 7} {z : Fin 7 → ℝ}
    (hz0 : z i0 = 0) (hpos : ∀ j, 0 < z (e j)) (hzp : ∀ i, z (pr i) = -z i)
    (he : Function.Injective e) (hpp : ∀ i, pr (pr i) = i) : Function.Injective (ρ i0 pr e) := by
  have hp : Function.Injective pr := fun a b h => by rw [← hpp a, h, hpp b]
  have p0 := hpos 0
  have p1 := hpos 1
  have p2 := hpos 2
  have q0 := hzp (e 0)
  have q1 := hzp (e 1)
  have q2 := hzp (e 2)
  intro a b h
  have hz := congrArg z h
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ρ0, ρ1, ρ2, ρ3, ρ4, ρ5,
      ρ6] at h hz ⊢ <;>
    first
    | (exfalso; linarith)
    | exact absurd (he h) (by decide)
    | exact absurd (he (hp h)) (by decide)

/-! ## 镜面给出的标号数据 -/

theorem mirror_data {X : Points 7} (hc : Configuration X) {u : E} (hu : ‖u‖ = 1)
    (hpres : Preserves X (reflection u)) (hfix : (fixed X u).ncard = 1) :
    ∃ (i0 : Fin 7) (pr : Fin 7 → Fin 7) (e : Fin 3 → Fin 7),
      ⟪X i0, u⟫ = 0 ∧ (∀ i, X (pr i) = reflection u (X i)) ∧ (∀ i, pr (pr i) = i) ∧
      Function.Injective e ∧ ∀ j, 0 < ⟪X (e j), u⟫ := by
  -- 唯一固定点
  have hfixset : fixed X u = X '' {i | ⟪X i, u⟫ = 0} := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, (refl_fix_iff hu _).mp h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, rfl⟩, (refl_fix_iff hu _).mpr h⟩
  have hcard : {i | ⟪X i, u⟫ = 0}.ncard = 1 := by
    rw [← Set.ncard_image_of_injective _ hc.1, ← hfixset, hfix]
  obtain ⟨i0, hi0⟩ := Set.ncard_eq_one.mp hcard
  have z0 : ⟪X i0, u⟫ = 0 := by
    have : i0 ∈ {i | ⟪X i, u⟫ = 0} := by rw [hi0]; exact Set.mem_singleton i0
    exact this
  have zuniq : ∀ i, ⟪X i, u⟫ = 0 → i = i0 := fun i h => by
    have : i ∈ {i | ⟪X i, u⟫ = 0} := h
    rw [hi0] at this; exact this
  -- 镜像配对
  have hmem : ∀ i, ∃ j, X j = reflection u (X i) := fun i => by
    have : reflection u (X i) ∈ Set.range X := hpres ▸ Set.mem_image_of_mem _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hj⟩
  choose pr hpr using hmem
  have zp : ∀ i, ⟪X (pr i), u⟫ = -⟪X i, u⟫ := fun i => by rw [hpr, refl_inner_u hu]
  have hpp : ∀ i, pr (pr i) = i := fun i => hc.1 (by rw [hpr, hpr, refl_refl hu])
  have hpinj : Function.Injective pr := fun a b h => by rw [← hpp a, h, hpp b]
  -- 法向坐标为正的恰有三点
  let P := Finset.univ.filter (fun i : Fin 7 => 0 < ⟪X i, u⟫)
  let N := Finset.univ.filter (fun i : Fin 7 => ⟪X i, u⟫ < 0)
  let Z := Finset.univ.filter (fun i : Fin 7 => ⟪X i, u⟫ = 0)
  have hZ : Z = {i0} := by
    ext i
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨zuniq i, fun h => h ▸ z0⟩
  have hN : N = P.image pr := by
    ext i
    simp only [N, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨pr i, by rw [zp]; linarith, hpp i⟩
    · rintro ⟨j, hj, rfl⟩
      rw [zp]; linarith
  have hNc : N.card = P.card := by rw [hN, Finset.card_image_of_injective _ hpinj]
  have hunion : P ∪ N ∪ Z = Finset.univ := by
    ext i
    simp only [P, N, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy (⟪X i, u⟫) 0 with h | h | h
    · left; right; exact h
    · right; exact h
    · left; left; exact h
  have hd1 : Disjoint P N := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
  have hd2 : Disjoint (P ∪ N) Z := by
    rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
  have hP : P.card = 3 := by
    have h7 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hNc, hZ,
      Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h7
    omega
  refine ⟨i0, pr, P.orderEmbOfFin hP, z0, hpr, hpp, (P.orderEmbOfFin hP).injective, fun j => ?_⟩
  exact (Finset.mem_filter.mp (P.orderEmbOfFin_mem hP j)).2

theorem resum {i0 : Fin 7} {pr : Fin 7 → Fin 7} {e : Fin 3 → Fin 7}
    (hb : Function.Bijective (ρ i0 pr e)) (g : Fin 7 → ℝ) :
    ∑ i, g i = g i0 + (g (e 0) + g (pr (e 0))) + (g (e 1) + g (pr (e 1))) +
      (g (e 2) + g (pr (e 2))) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ hb) g, Fin.sum_univ_seven]
  simp only [Equiv.ofBijective_apply, ρ0, ρ1, ρ2, ρ3, ρ4, ρ5, ρ6]
  ring

/-! ## 三组投影的代数 -/

/-- 三组投影满足二设计方程时，经重标号与反射与设计弧对齐。 -/
theorem classify_xy (x y : Fin 3 → ℝ) (E1 : x 0 + x 1 + x 2 = -1 / 2)
    (E2 : y 0 + y 1 + y 2 = 0) (E3 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 / 3)
    (E4 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 7 / 6) (E5 : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0) :
    ∃ (τ : Equiv.Perm (Fin 3)) (ε v : ℝ), Sign ε ∧ arcRange v ∧
      ∀ j, x (τ j) = ax v j ∧ y (τ j) = ε * ay v j := by
  have s14 : (0 : ℝ) < √14 := Real.sqrt_pos.mpr (by norm_num)
  have s7 : (0 : ℝ) < √7 := Real.sqrt_pos.mpr (by norm_num)
  let A : Fin 3 → ℝ := fun j => (6 * x j + 1) / √14
  let Bv : Fin 3 → ℝ := fun j => 3 * y j / √7
  have tA : A 0 + A 1 + A 2 = 0 := by
    have : A 0 + A 1 + A 2 = (6 * (x 0 + x 1 + x 2) + 3) / √14 := by simp only [A]; ring
    rw [this, E1]; norm_num
  have tB : Bv 0 + Bv 1 + Bv 2 = 0 := by
    have : Bv 0 + Bv 1 + Bv 2 = 3 * (y 0 + y 1 + y 2) / √7 := by simp only [Bv]; ring
    rw [this, E2]; norm_num
  have tAA : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 = 3 / 2 := by
    have : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 =
        (36 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 12 * (x 0 + x 1 + x 2) + 3) / 14 := by
      simp only [A, div_pow, sqrt14_sq]; ring
    rw [this, E3, E1]; norm_num
  have tBB : Bv 0 ^ 2 + Bv 1 ^ 2 + Bv 2 ^ 2 = 3 / 2 := by
    have : Bv 0 ^ 2 + Bv 1 ^ 2 + Bv 2 ^ 2 = 9 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / 7 := by
      simp only [Bv, div_pow, sqrt7_sq]; ring
    rw [this, E4]; norm_num
  have tAB : A 0 * Bv 0 + A 1 * Bv 1 + A 2 * Bv 2 = 0 := by
    have : A 0 * Bv 0 + A 1 * Bv 1 + A 2 * Bv 2 =
        (18 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) + 3 * (y 0 + y 1 + y 2)) / (√14 * √7) := by
      simp only [A, Bv]; ring
    rw [this, E5, E2]; norm_num
  obtain ⟨τ, ε, v, hε, hv, hmatch⟩ := classify_tight A Bv tA tB tAA tBB tAB
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨τ, ε, v, hε, hv, fun j => ⟨?_, ?_⟩⟩
  · have h : (6 * x (τ j) + 1) / √14 = cos (ang v j) := (hmatch j).1
    have h' : 6 * x (τ j) + 1 = √14 * cos (ang v j) := by
      rw [← h, mul_div_cancel₀ _ s14.ne']
    simp only [ax]; linarith
  · have h : ε * (3 * y (τ j) / √7) = sin (ang v j) := (hmatch j).2
    have h' : ε * (3 * y (τ j)) = √7 * sin (ang v j) := by
      rw [← h]; field_simp
    calc y (τ j) = (ε * ε) * y (τ j) := by rw [hε2, one_mul]
      _ = ε * (ε * (3 * y (τ j))) / 3 := by ring
      _ = ε * (√7 * sin (ang v j)) / 3 := by rw [h']
      _ = ε * ay v j := by simp only [ay]; ring

/-! ## 第一部分正向 -/

theorem forward (hM101 : M101) {X : Points 7} (hc : Configuration X) {u : E} (hm : Mirror X u)
    (hfix : (fixed X u).ncard = 1) (hd : IsDesign2 X) :
    ∃ v, arcRange v ∧ shape X = shape (designArc v) := by
  obtain ⟨hu, hpres⟩ := hm
  have huu := inner_uu hu
  obtain ⟨i0, pr, e, z0, hpr, hpp, he, hpos⟩ := mirror_data hc hu hpres hfix
  have zp : ∀ i, ⟪X (pr i), u⟫ = -⟪X i, u⟫ := fun i => by rw [hpr, refl_inner_u hu]
  -- 正交标架
  obtain ⟨f, hf⟩ : ∃ f, f = X i0 := ⟨_, rfl⟩
  have hff : ⟪f, f⟫ = 1 := by rw [hf, real_inner_self_eq_norm_sq, hc.2 i0]; norm_num
  have hfu : ⟪f, u⟫ = 0 := by rw [hf]; exact z0
  have huf : ⟪u, f⟫ = 0 := by rw [real_inner_comm]; exact hfu
  obtain ⟨w, hw⟩ : ∃ w, w = cross u f := ⟨_, rfl⟩
  have hww : ⟪w, w⟫ = 1 := by rw [hw]; exact cross_self u f huu hff huf
  have hwu : ⟪w, u⟫ = 0 := by rw [hw]; exact cross_u u f
  have hwf : ⟪w, f⟫ = 0 := by rw [hw]; exact cross_f u f
  have hfw : ⟪f, w⟫ = 0 := by rw [real_inner_comm]; exact hwf
  have par := parseval f w u hff hww huu hfw hfu hwu
  have hbij (τ : Equiv.Perm (Fin 3)) : Function.Bijective (ρ i0 pr (e ∘ τ)) :=
    Finite.injective_iff_bijective.mp
      (ρ_injective (z := fun i => ⟪X i, u⟫) z0 (fun j => hpos (τ j)) zp (he.comp τ.injective)
        hpp)
  have hb1 : Function.Bijective (ρ i0 pr e) := hbij 1
  -- 二设计条件化为三组投影的方程
  have xp (i : Fin 7) : ⟪X (pr i), f⟫ = ⟪X i, f⟫ := by rw [hpr, refl_inner _ _ hfu]
  have yp (i : Fin 7) : ⟪X (pr i), w⟫ = ⟪X i, w⟫ := by rw [hpr, refl_inner _ _ hwu]
  have x0 : ⟪X i0, f⟫ = 1 := by rw [← hf]; exact hff
  have y0 : ⟪X i0, w⟫ = 0 := by rw [← hf]; exact hfw
  have m1 := mean_zero hd f
  have m2 := mean_zero hd w
  have m3 := moment hd f f
  have m4 := moment hd w w
  have m5 := moment hd f w
  rw [resum hb1 (fun i => ⟪X i, f⟫)] at m1
  rw [resum hb1 (fun i => ⟪X i, w⟫)] at m2
  rw [resum hb1 (fun i => ⟪X i, f⟫ * ⟪X i, f⟫)] at m3
  rw [resum hb1 (fun i => ⟪X i, w⟫ * ⟪X i, w⟫)] at m4
  rw [resum hb1 (fun i => ⟪X i, f⟫ * ⟪X i, w⟫)] at m5
  simp only [xp, yp, x0, y0, hff, hww, hfw] at m1 m2 m3 m4 m5
  norm_num at m3 m4 m5
  obtain ⟨τ, ε, v, hε, hv, hmatch⟩ := classify_xy (fun j => ⟪X (e j), f⟫)
    (fun j => ⟪X (e j), w⟫) (by linear_combination (1 / 2 : ℝ) * m1)
    (by linear_combination (1 / 2 : ℝ) * m2) (by linear_combination (1 / 2 : ℝ) * m3)
    (by linear_combination (1 / 2 : ℝ) * m4) (by linear_combination (1 / 2 : ℝ) * m5)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have cx (j : Fin 3) : ⟪X (e (τ j)), f⟫ = ax v j := (hmatch j).1
  have cy (j : Fin 3) : ⟪X (e (τ j)), w⟫ = ε * ay v j := (hmatch j).2
  -- 高度
  have cz (j : Fin 3) : ⟪X (e (τ j)), u⟫ = ah v j := by
    have hn := par (X (e (τ j))) (X (e (τ j)))
    rw [real_inner_self_eq_norm_sq, hc.2, cx, cy] at hn
    have hsq : ⟪X (e (τ j)), u⟫ ^ 2 = 1 - ax v j ^ 2 - ay v j ^ 2 := by
      linear_combination (-1 : ℝ) * hn - (ay v j ^ 2) * hε2
    simp only [ah, ← hsq]
    exact (Real.sqrt_sq (hpos (τ j)).le).symm
  -- 七点逐一比较
  have coord (k : Fin 7) : ⟪X (ρ i0 pr (e ∘ τ) k), f⟫ = designArc v k 0 ∧
      ⟪X (ρ i0 pr (e ∘ τ) k), w⟫ = ε * designArc v k 1 ∧
      ⟪X (ρ i0 pr (e ∘ τ) k), u⟫ = designArc v k 2 := by
    fin_cases k <;>
      simp [ρ0, ρ1, ρ2, ρ3, ρ4, ρ5, ρ6, d0, d1, d2, d3, d4, d5, d6, xyz_apply0, xyz_apply1,
        xyz_apply2, xp, yp, zp, x0, y0, z0, cx, cy, cz]
  have gram (k l : Fin 7) : ⟪X (ρ i0 pr (e ∘ τ) k), X (ρ i0 pr (e ∘ τ) l)⟫ =
      ⟪designArc v k, designArc v l⟫ := by
    obtain ⟨a1, a2, a3⟩ := coord k
    obtain ⟨b1, b2, b3⟩ := coord l
    rw [par, a1, a2, a3, b1, b2, b3, ip]
    linear_combination (designArc v k 1 * designArc v l 1) * hε2
  refine ⟨v, hv, (hM101 7 X (designArc v)).1.mpr
    ⟨(Equiv.ofBijective _ (hbij τ)).symm, fun i j => ?_⟩⟩
  have hi := Equiv.ofBijective_apply_symm_apply _ (hbij τ) i
  have hj := Equiv.ofBijective_apply_symm_apply _ (hbij τ) j
  conv_lhs => rw [← hi, ← hj]
  exact gram _ _

end Sphere.Work.M815
