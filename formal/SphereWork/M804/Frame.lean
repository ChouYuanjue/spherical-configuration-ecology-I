import SphereWork.M804.Ref

/-!
# M804：标架、全等与点的配对

叉积、正交标架的 Parseval 恒等式和单位法向量的存在改编自已合并的 M811 辅助文件
（及其在 M344 中的改写）。`congr_of_coords` 把"七个点在某正交标架下的坐标与代表相同"
经 M101 化为全等。保持点集的对合在下标上诱导对合 `τ`；七点时 `τ` 的不动点个数为奇数，
选出三对互不相交的点对 `{a, τa}`、`{b, τb}`、`{c, τc}`，与唯一不动点合起来恰为全部下标。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M804
open Sphere Sphere.Tasks

/-! ## 正交标架（改编自 M811） -/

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

theorem congr_of_coords (hM101 : M101) (X : Points 7) (G : Fin 7 → Fin 7)
    (hG : Function.Injective G) (F0 F1 F2 : E) (h00 : ⟪F0, F0⟫ = 1) (h11 : ⟪F1, F1⟫ = 1)
    (h22 : ⟪F2, F2⟫ = 1) (h01 : ⟪F0, F1⟫ = 0) (h02 : ⟪F0, F2⟫ = 0) (h12 : ⟪F1, F2⟫ = 0)
    (hc : ∀ j, ⟪X (G j), F0⟫ = ref j 0 ∧ ⟪X (G j), F1⟫ = ref j 1 ∧
      ⟪X (G j), F2⟫ = ref j 2) :
    shape X = shape ref := by
  have hbij := (Finite.injective_iff_bijective).mp hG
  have key : ∀ i j, ⟪ref i, ref j⟫ = ⟪X (Equiv.ofBijective G hbij i),
      X (Equiv.ofBijective G hbij j)⟫ := by
    intro i j
    simp only [Equiv.ofBijective_apply]
    rw [parseval F0 F1 F2 h00 h11 h22 h01 h02 h12 (X (G i)) (X (G j))]
    obtain ⟨a0, a1, a2⟩ := hc i
    obtain ⟨b0, b1, b2⟩ := hc j
    rw [a0, a1, a2, b0, b1, b2, ip]
  exact ((hM101 7 ref X).1.mpr ⟨Equiv.ofBijective G hbij, key⟩).symm

/-! ## 对合与配对 -/

theorem maxLe_of_ne {X : Points 7} {q : ℝ} (hX : MaxLe X q) {i j : Fin 7} (hij : i ≠ j) :
    ⟪X i, X j⟫ ≤ q := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hX i j h
  · rw [real_inner_comm]; exact hX j i h

theorem index_of_preserves (X : Points 7) (g : E → E) (hp : Preserves X g) :
    ∃ τ : Fin 7 → Fin 7, ∀ i, X (τ i) = g (X i) := by
  have hmem (i : Fin 7) : ∃ j, X j = g (X i) := by
    have : g (X i) ∈ Set.range X := by rw [← hp]; exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    exact this
  choose τ hτ using hmem
  exact ⟨τ, hτ⟩

theorem invol_of {X : Points 7} (hX : Function.Injective X) {g : E → E}
    (hg : ∀ x, g (g x) = x) {τ : Fin 7 → Fin 7} (hτ : ∀ i, X (τ i) = g (X i)) :
    Function.Involutive τ := by
  intro i
  apply hX
  rw [hτ, hτ, hg]

open Classical in
theorem fixed_card_odd (τ : Fin 7 → Fin 7) (hτ : Function.Involutive τ) :
    (Finset.univ.filter (fun x => τ x = x)).card % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : τ^[2 ^ 1] = id := by funext x; simp [hτ x]
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) h2
  rw [Fintype.card_fin] at hmod
  have hc : Fintype.card (Function.fixedPoints τ) =
      (Finset.univ.filter (fun x => τ x = x)).card := by
    rw [← Fintype.card_subtype]
    rfl
  rw [hc] at hmod
  exact hmod.symm

/-- 不动点至多两个时恰有一个。 -/
theorem unique_fixed (τ : Fin 7 → Fin 7) (hτ : Function.Involutive τ)
    (h2 : ∀ i j k, τ i = i → τ j = j → τ k = k → i ≠ j → k = i ∨ k = j) :
    ∃ i0, ∀ i, τ i = i ↔ i = i0 := by
  classical
  have hodd := fixed_card_odd τ hτ
  obtain ⟨i0, hi0⟩ : ∃ i0, τ i0 = i0 := by
    by_contra hnone
    push Not at hnone
    have : Finset.univ.filter (fun x => τ x = x) = ∅ := by
      ext x; simp [hnone x]
    rw [this] at hodd
    simp at hodd
  refine ⟨i0, fun i => ⟨fun hi => ?_, fun h => h ▸ hi0⟩⟩
  by_contra hne
  have hset : Finset.univ.filter (fun x => τ x = x) = {i, i0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun hk => h2 i i0 k hi hi0 hk hne, fun hk => by rcases hk with rfl | rfl <;> assumption⟩
  rw [hset, Finset.card_pair hne] at hodd
  simp at hodd

/-- 两个下标所在的点对不相交。 -/
def Sep (τ : Fin 7 → Fin 7) (x y : Fin 7) : Prop := x ≠ y ∧ x ≠ τ y

theorem Sep.symm {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ) {x y : Fin 7}
    (h : Sep τ x y) : Sep τ y x :=
  ⟨h.1.symm, fun e => h.2 (by rw [e, hτ])⟩

theorem Sep.swap_left {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ) {x y : Fin 7}
    (h : Sep τ x y) : Sep τ (τ x) y :=
  ⟨fun e => h.2 (by rw [← e, hτ]), fun e => h.1 (hτ.injective e)⟩

theorem Sep.swap_right {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ) {x y : Fin 7}
    (h : Sep τ x y) : Sep τ x (τ y) :=
  ⟨h.2, fun e => h.1 (by rw [e, hτ])⟩

theorem exists_not_mem (s : Finset (Fin 7)) (hs : s.card < 7) : ∃ x, x ∉ s := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin 7)) ⊆ s := fun x _ => h x
  have := Finset.card_le_card this
  simp at this
  omega

theorem exists_pairs (τ : Fin 7 → Fin 7) (hτ : Function.Involutive τ) (i0 : Fin 7) :
    ∃ a b c : Fin 7, a ≠ i0 ∧ b ≠ i0 ∧ c ≠ i0 ∧ Sep τ a b ∧ Sep τ a c ∧ Sep τ b c := by
  classical
  obtain ⟨a, ha⟩ := exists_not_mem {i0} (by simp)
  obtain ⟨b, hb⟩ := exists_not_mem {i0, a, τ a}
    (lt_of_le_of_lt (Finset.card_le_three) (by norm_num))
  obtain ⟨c, hc⟩ := exists_not_mem {i0, a, τ a, b, τ b} (lt_of_le_of_lt
    (Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ (Finset.card_le_four))) (by norm_num))
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at ha hb hc
  refine ⟨a, b, c, ha, hb.1, hc.1, ⟨fun e => hb.2.1 e.symm, fun e => hb.2.2 (by rw [e, hτ])⟩,
    ⟨fun e => hc.2.1 e.symm, fun e => hc.2.2.1 (by rw [e, hτ])⟩,
    ⟨fun e => hc.2.2.2.1 e.symm, fun e => hc.2.2.2.2 (by rw [e, hτ])⟩⟩

/-- 唯一不动点与三对点组成全部七个下标。 -/
theorem G_inj (τ : Fin 7 → Fin 7) (hτ : Function.Involutive τ) (i0 : Fin 7)
    (hfix : ∀ i, τ i = i ↔ i = i0) {a b c : Fin 7} (ha : a ≠ i0) (hb : b ≠ i0) (hc : c ≠ i0)
    (hab : Sep τ a b) (hac : Sep τ a c) (hbc : Sep τ b c) :
    Function.Injective ![i0, a, τ a, b, τ b, c, τ c] := by
  have hi0 : τ i0 = i0 := (hfix i0).mpr rfl
  have nf (x : Fin 7) (hx : x ≠ i0) : τ x ≠ x := fun e => hx ((hfix x).mp e)
  have ni (x : Fin 7) (hx : x ≠ i0) : τ x ≠ i0 := fun e => hx (by rw [← hτ x, e, hi0])
  have s1 (x y : Fin 7) (h : Sep τ x y) : τ x ≠ y := fun e => h.2 (by rw [← e, hτ])
  have s2 (x y : Fin 7) (h : Sep τ x y) : τ x ≠ τ y := fun e => h.1 (hτ.injective e)
  have d01 := ha.symm
  have d02 := (ni a ha).symm
  have d03 := hb.symm
  have d04 := (ni b hb).symm
  have d05 := hc.symm
  have d06 := (ni c hc).symm
  have d12 := (nf a ha).symm
  have d13 := hab.1
  have d14 := hab.2
  have d15 := hac.1
  have d16 := hac.2
  have d23 := s1 a b hab
  have d24 := s2 a b hab
  have d25 := s1 a c hac
  have d26 := s2 a c hac
  have d34 := (nf b hb).symm
  have d35 := hbc.1
  have d36 := hbc.2
  have d45 := s1 b c hbc
  have d46 := s2 b c hbc
  have d56 := (nf c hc).symm
  intro x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hxy <;>
    first
    | rfl
    | (exfalso; first
        | exact d01 hxy | exact d02 hxy | exact d03 hxy | exact d04 hxy | exact d05 hxy
        | exact d06 hxy | exact d12 hxy | exact d13 hxy | exact d14 hxy | exact d15 hxy
        | exact d16 hxy | exact d23 hxy | exact d24 hxy | exact d25 hxy | exact d26 hxy
        | exact d34 hxy | exact d35 hxy | exact d36 hxy | exact d45 hxy | exact d46 hxy
        | exact d56 hxy
        | exact d01 hxy.symm | exact d02 hxy.symm | exact d03 hxy.symm | exact d04 hxy.symm
        | exact d05 hxy.symm | exact d06 hxy.symm | exact d12 hxy.symm | exact d13 hxy.symm
        | exact d14 hxy.symm | exact d15 hxy.symm | exact d16 hxy.symm | exact d23 hxy.symm
        | exact d24 hxy.symm | exact d25 hxy.symm | exact d26 hxy.symm | exact d34 hxy.symm
        | exact d35 hxy.symm | exact d36 hxy.symm | exact d45 hxy.symm | exact d46 hxy.symm
        | exact d56 hxy.symm)

end Sphere.Work.M804
