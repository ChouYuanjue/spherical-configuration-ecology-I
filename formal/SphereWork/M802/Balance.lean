import SphereWork.M802.Force

/-!
# M802：单纯形分块的力平衡

把点集分成正四面体 `A` 与补集。补集每一点都是十个候选点之一，候选点两两不同，
也不同于顶点，于是点集上的求和化为四个顶点加上带重数 `N c` 的候选点。
在每个顶点取两个切向量，切向力为零给出关于 `N` 的线性方程。
-/

noncomputable section
open scoped RealInnerProductSpace
open Real

namespace Sphere.Work.M802
open Sphere Sphere.Tasks

/-! ## 候选点的坐标表 -/

/-- 候选点在标架中的坐标。 -/
def tabE : Fin 10 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1],
    ![-κ, -κ, -κ], ![-κ, κ, κ], ![κ, -κ, κ], ![κ, κ, -κ]]

/-- 顶点在标架中的坐标。 -/
def tabV : Fin 4 → Fin 3 → ℝ :=
  ![![κ, κ, κ], ![κ, -κ, -κ], ![-κ, κ, -κ], ![-κ, -κ, κ]]

/-- 候选点与顶点的内积。 -/
def tabA : Fin 4 → Fin 10 → ℝ :=
  ![![κ, κ, κ, -κ, -κ, -κ, -1, 1 / 3, 1 / 3, 1 / 3],
    ![κ, -κ, -κ, -κ, κ, κ, 1 / 3, -1, 1 / 3, 1 / 3],
    ![-κ, κ, -κ, κ, -κ, κ, 1 / 3, 1 / 3, -1, 1 / 3],
    ![-κ, -κ, κ, κ, κ, -κ, 1 / 3, 1 / 3, 1 / 3, -1]]

theorem κ_lt_one : κ < 1 := by
  have h := hκ
  nlinarith [κ_pos]

section
variable {A : Fin 4 → E} (hA : SimplexAt (d := 3) A)
include hA

theorem A_E (l : Fin 4) (j : Fin 3) : ⟪A l, ef A j⟫ = κ * η l j := by
  rw [real_inner_comm]; exact ef_A hA j l

theorem ef_norm (j : Fin 3) : ‖ef A j‖ = 1 := by
  have h := ef_ef hA j j
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (ef A j)]

theorem cand_E (c : Fin 10) (j : Fin 3) : ⟪cand A c, ef A j⟫ = tabE c j := by
  have e := ef_ef hA
  have nrm := ef_norm hA
  have a := A_E hA
  fin_cases c <;> fin_cases j <;> simp [cand, tabE, e, nrm, inner_neg_left, a, η]

theorem cand_A (i : Fin 4) (c : Fin 10) : ⟪A i, cand A c⟫ = tabA i c := by
  have g := gram hA
  have a := A_E hA
  have nA := hA.1
  fin_cases c <;> fin_cases i <;> simp [cand, tabA, g, nA, inner_neg_right, a, η] <;> norm_num

/-- 四个顶点与十个候选点两两不同。 -/
def pt (A : Fin 4 → E) : Fin 4 ⊕ Fin 10 → E := Sum.elim A (cand A)

theorem pt_coords (a : Fin 4 ⊕ Fin 10) (j : Fin 3) :
    ⟪pt A a, ef A j⟫ = Sum.elim (fun l => tabV l j) (fun c => tabE c j) a := by
  rcases a with l | c
  · rw [show pt A (Sum.inl l) = A l from rfl, A_E hA]
    fin_cases l <;> fin_cases j <;> simp [tabV, η]
  · exact cand_E hA c j

theorem pt_injective : Function.Injective (pt A) := by
  have k0 := κ_pos
  have k1 := κ_lt_one
  intro a b hab
  have h0 := pt_coords hA a 0
  have h1 := pt_coords hA a 1
  have h2 := pt_coords hA a 2
  rw [hab, pt_coords hA b 0] at h0
  rw [hab, pt_coords hA b 1] at h1
  rw [hab, pt_coords hA b 2] at h2
  rcases a with l | c <;> rcases b with l' | c' <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h0 h1 h2 ⊢
  · fin_cases l <;> fin_cases l' <;>
      simp [tabV] at h0 h1 h2 ⊢ <;> linarith
  · fin_cases l <;> fin_cases c' <;>
      simp [tabV, tabE] at h0 h1 h2 ⊢ <;> linarith
  · fin_cases c <;> fin_cases l' <;>
      simp [tabV, tabE] at h0 h1 h2 ⊢ <;> linarith
  · fin_cases c <;> fin_cases c' <;>
      simp [tabE] at h0 h1 h2 ⊢ <;> linarith

end

/-! ## 点集求和的分解 -/

/-- 候选点 `c` 在点集中出现的次数。 -/
def mult {n : ℕ} (X : Points n) (A : Fin 4 → E) (c : Fin 10) : ℕ :=
  (Finset.univ.filter (fun j => X j = cand A c)).card

theorem mult_le {n : ℕ} {X : Points n} (hc : Configuration X) (A : Fin 4 → E) (c : Fin 10) :
    mult X A c ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hc.1 (ha.trans hb.symm)

theorem decompose {n : ℕ} {X : Points n} (hc : Configuration X) {A : Fin 4 → E}
    (hA : SimplexAt (d := 3) A) (hsub : Set.range A ⊆ Set.range X)
    (hcls : ∀ j, ∃ a, X j = pt A a) (h : E → ℝ) :
    ∑ j, h (X j) = ∑ l, h (A l) + ∑ c, (mult X A c : ℝ) * h (cand A c) := by
  have key (j : Fin n) : h (X j) = ∑ a, if X j = pt A a then h (pt A a) else 0 := by
    obtain ⟨a0, ha0⟩ := hcls j
    rw [Finset.sum_eq_single a0]
    · simp [ha0]
    · intro b _ hb
      rw [ite_eq_right]
      intro e
      exact hb (pt_injective hA (e.symm.trans ha0))
    · simp
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_comm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨j0, hj0⟩ := hsub ⟨l, rfl⟩
    rw [Finset.sum_eq_single j0]
    · simp [pt, hj0]
    · intro b _ hb
      rw [ite_eq_right]
      intro e
      exact hb (hc.1 (e.trans hj0.symm))
    · simp
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rfl

/-! ## 顶点处的切向力方程 -/

theorem force_eq {f : ℝ → ℝ} {n : ℕ} {X : Points n} (hc : Configuration X)
    (hst : Stationary f X) {A : Fin 4 → E} (hA : SimplexAt (d := 3) A)
    (hsub : Set.range A ⊆ Set.range X) (hcls : ∀ j, ∃ a, X j = pt A a)
    (i : Fin 4) (τ : E) (hτ : ⟪A i, τ⟫ = 0) :
    ∑ c, (mult X A c : ℝ) * (deriv f (tabA i c) * ⟪τ, cand A c⟫) = 0 := by
  obtain ⟨q, hq⟩ := hsub ⟨i, rfl⟩
  have ht := tangent_force hst q τ (by rw [hq]; exact hτ)
  rw [decompose hc hA hsub hcls (fun y => deriv f ⟪X q, y⟫ * ⟪τ, y⟫)] at ht
  simp only [hq, cand_A hA] at ht
  have g := gram hA
  have hs : ⟪τ, A 0⟫ + ⟪τ, A 1⟫ + ⟪τ, A 2⟫ + ⟪τ, A 3⟫ = 0 := by
    rw [← inner_add_right, ← inner_add_right, ← inner_add_right, simplex_sum hA, inner_zero_right]
  have hτ' : ⟪τ, A i⟫ = 0 := by rw [real_inner_comm]; exact hτ
  have hv : ∑ l, deriv f ⟪A i, A l⟫ * ⟪τ, A l⟫ = 0 := by
    rw [Fin.sum_univ_four, g, g, g, g]
    fin_cases i <;> simp at hτ' ⊢ <;> linear_combination (deriv f (-1 / 3)) * hs +
      (deriv f 1 - deriv f (-1 / 3)) * hτ'
  rw [hv, zero_add] at ht
  exact ht

/-! ## 纯代数：占用数与计数 -/

/-- 由平衡方程与凸性得到的计数结论。 -/
theorem algebra_core (m : Fin 10 → ℕ) (hm : ∀ c, m c ≤ 1) (gp gm gc κ : ℝ) (hκ0 : 0 < κ)
    (hκ2 : κ * κ = 1 / 3) (hgm : 0 < gm) (hgpm : gm < gp) (hgc : 0 < gc)
    (hconv : gc ≤ (1 + κ) / 2 * gp + (1 - (1 + κ) / 2) * gm)
    (hB01 : (m 0 + m 3 : ℝ) = m 1 + m 4) (hB12 : (m 1 + m 4 : ℝ) = m 2 + m 5)
    (hU0 : ((m 0 : ℝ) - m 3) * ((gp + gm) / 2) = κ * gc * (m 6 + m 7 - m 8 - m 9))
    (hU1 : ((m 1 : ℝ) - m 4) * ((gp + gm) / 2) = κ * gc * (m 6 - m 7 + m 8 - m 9))
    (hU2 : ((m 2 : ℝ) - m 5) * ((gp + gm) / 2) = κ * gc * (m 6 - m 7 - m 8 + m 9)) :
    (m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8 + m 9 = 3 → False) ∧
    (m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8 + m 9 = 4 →
      m 6 = 1 ∧ m 7 = 1 ∧ m 8 = 1 ∧ m 9 = 1) := by
  have b01 : m 0 + m 3 = m 1 + m 4 := by exact_mod_cast hB01
  have b12 : m 1 + m 4 = m 2 + m 5 := by exact_mod_cast hB12
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  have h4 := hm 4
  have h5 := hm 5
  have h6 := hm 6
  have h7 := hm 7
  have h8 := hm 8
  have h9 := hm 9
  have hs : 0 < (gp + gm) / 2 := by linarith
  have hk : 0 < κ * gc := mul_pos hκ0 hgc
  -- 沿轴的点全无时，各 `S_j` 为零，反顶点个数相等
  have none_axis (hz : m 0 + m 3 = 0) : m 6 = m 7 ∧ m 7 = m 8 ∧ m 8 = m 9 := by
    have z0 : m 0 = 0 := by omega
    have z3 : m 3 = 0 := by omega
    have z1 : m 1 = 0 := by omega
    have z4 : m 4 = 0 := by omega
    have z2 : m 2 = 0 := by omega
    have z5 : m 5 = 0 := by omega
    rw [z0, z3] at hU0
    rw [z1, z4] at hU1
    rw [z2, z5] at hU2
    have s0 : ((m 6 : ℝ) + m 7 - m 8 - m 9) = 0 := by
      have h' : κ * gc * ((m 6 : ℝ) + m 7 - m 8 - m 9) = 0 := by rw [← hU0]; push_cast; ring
      exact (mul_eq_zero.mp h').resolve_left hk.ne'
    have s1 : ((m 6 : ℝ) - m 7 + m 8 - m 9) = 0 := by
      have h' : κ * gc * ((m 6 : ℝ) - m 7 + m 8 - m 9) = 0 := by rw [← hU1]; push_cast; ring
      exact (mul_eq_zero.mp h').resolve_left hk.ne'
    have s2 : ((m 6 : ℝ) - m 7 - m 8 + m 9) = 0 := by
      have h' : κ * gc * ((m 6 : ℝ) - m 7 - m 8 + m 9) = 0 := by rw [← hU2]; push_cast; ring
      exact (mul_eq_zero.mp h').resolve_left hk.ne'
    have e1 : (m 6 : ℝ) = m 7 := by linarith
    have e2 : (m 7 : ℝ) = m 8 := by linarith
    have e3 : (m 8 : ℝ) = m 9 := by linarith
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3⟩
  constructor
  · intro htot
    rcases Nat.lt_or_ge (m 0 + m 3) 1 with hz | hz
    · obtain ⟨a, b, c⟩ := none_axis (by omega)
      omega
    · -- 每轴恰有一点，反顶点全无
      have q6 : m 6 = 0 := by omega
      have q7 : m 7 = 0 := by omega
      have q8 : m 8 = 0 := by omega
      have q9 : m 9 = 0 := by omega
      rw [q6, q7, q8, q9] at hU0
      have hd : ((m 0 : ℝ) - m 3) = 0 := by
        have h' : ((m 0 : ℝ) - m 3) * ((gp + gm) / 2) = 0 := by rw [hU0]; push_cast; ring
        exact (mul_eq_zero.mp h').resolve_right hs.ne'
      have : m 0 = m 3 := by
        have : (m 0 : ℝ) = m 3 := by linarith
        exact_mod_cast this
      omega
  · intro htot
    rcases Nat.lt_or_ge (m 0 + m 3) 1 with hz | hz
    · obtain ⟨a, b, c⟩ := none_axis (by omega)
      omega
    · -- 每轴恰有一点，恰有一个反顶点：与凸性矛盾
      exfalso
      have hq : m 6 + m 7 + m 8 + m 9 = 1 := by omega
      have ha : m 0 + m 3 = 1 := by omega
      -- `(m0 - m3) s = κ g_c S_0`，两边绝对值为 `s` 与 `κ g_c`
      have hS0 : ((m 6 : ℝ) + m 7 - m 8 - m 9) = 1 ∨ ((m 6 : ℝ) + m 7 - m 8 - m 9) = -1 := by
        rcases Nat.lt_or_ge (m 6 + m 7) 1 with h | h
        · right
          have a6 : m 6 = 0 := by omega
          have a7 : m 7 = 0 := by omega
          have : m 8 + m 9 = 1 := by omega
          have : (m 8 : ℝ) + m 9 = 1 := by exact_mod_cast this
          rw [a6, a7]; push_cast; linarith
        · left
          have a8 : m 8 = 0 := by omega
          have a9 : m 9 = 0 := by omega
          have : m 6 + m 7 = 1 := by omega
          have : (m 6 : ℝ) + m 7 = 1 := by exact_mod_cast this
          rw [a8, a9]; push_cast; linarith
      have hA0 : ((m 0 : ℝ) - m 3) = 1 ∨ ((m 0 : ℝ) - m 3) = -1 := by
        rcases Nat.lt_or_ge (m 0) 1 with h | h
        · right
          have a0 : m 0 = 0 := by omega
          have a3 : m 3 = 1 := by omega
          rw [a0, a3]; norm_num
        · left
          have a0 : m 0 = 1 := by omega
          have a3 : m 3 = 0 := by omega
          rw [a0, a3]; norm_num
      have key : (gp + gm) / 2 = κ * gc := by
        rcases hA0 with e | e <;> rcases hS0 with f | f <;> rw [e, f] at hU0 <;> linarith
      have hκgm : 0 < κ * gm := mul_pos hκ0 hgm
      have t1 : gc ≤ (1 + κ) * ((gp + gm) / 2) := by linarith
      rw [key, show (1 + κ) * (κ * gc) = κ * gc + (κ * κ) * gc by ring, hκ2] at t1
      have t2 : 2 / 3 ≤ κ := by
        by_contra hlt
        push Not at hlt
        have : 0 < (2 / 3 - κ) * gc := mul_pos (by linarith) hgc
        linarith
      have := mul_le_mul t2 t2 (by norm_num) hκ0.le
      linarith

/-! ## 平衡方程 -/

section
variable {f : ℝ → ℝ} {n : ℕ} {X : Points n} (hc : Configuration X) (hst : Stationary f X)
  {A : Fin 4 → E} (hA : SimplexAt (d := 3) A) (hsub : Set.range A ⊆ Set.range X)
  (hcls : ∀ j, ∃ a, X j = pt A a)
include hc hst hA hsub hcls

theorem eqn (i : Fin 4) (j k : Fin 3) :
    ∑ c, (mult X A c : ℝ) * (deriv f (tabA i c) * (η i j * tabE c j - η i k * tabE c k)) = 0 := by
  have hτ : ⟪A i, η i j • ef A j - η i k • ef A k⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, A_E hA, A_E hA]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [η]
  have h := force_eq hc hst hA hsub hcls i _ hτ
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (cand A c) (ef A j), real_inner_comm (cand A c) (ef A k), cand_E hA, cand_E hA]

/-- 八条切向力方程的组合：三轴占用数相同，且 `u_j = 0`。 -/
theorem balance :
    2 * (deriv f κ - deriv f (-κ)) *
        ((mult X A 0 : ℝ) + mult X A 3 - mult X A 1 - mult X A 4) = 0 ∧
    2 * (deriv f κ - deriv f (-κ)) *
        ((mult X A 1 : ℝ) + mult X A 4 - mult X A 2 - mult X A 5) = 0 ∧
    ((mult X A 1 : ℝ) - mult X A 4) * ((deriv f κ + deriv f (-κ)) / 2) -
        κ * deriv f (1 / 3) * (mult X A 6 - mult X A 7 + mult X A 8 - mult X A 9) = 0 ∧
    ((mult X A 2 : ℝ) - mult X A 5) * ((deriv f κ + deriv f (-κ)) / 2) -
        κ * deriv f (1 / 3) * (mult X A 6 - mult X A 7 - mult X A 8 + mult X A 9) = 0 ∧
    ((mult X A 0 : ℝ) - mult X A 3) * ((deriv f κ + deriv f (-κ)) / 2) -
        κ * deriv f (1 / 3) * (mult X A 6 + mult X A 7 - mult X A 8 - mult X A 9) +
        (deriv f κ - deriv f (-κ)) / 2 *
          ((mult X A 0 : ℝ) + mult X A 3 - mult X A 1 - mult X A 4) = 0 := by
  have e001 := eqn hc hst hA hsub hcls 0 0 1
  have e101 := eqn hc hst hA hsub hcls 1 0 1
  have e201 := eqn hc hst hA hsub hcls 2 0 1
  have e301 := eqn hc hst hA hsub hcls 3 0 1
  have e012 := eqn hc hst hA hsub hcls 0 1 2
  have e112 := eqn hc hst hA hsub hcls 1 1 2
  have e212 := eqn hc hst hA hsub hcls 2 1 2
  have e312 := eqn hc hst hA hsub hcls 3 1 2
  simp [Fin.sum_univ_succ, tabA, tabE, η] at e001 e101 e201 e301 e012 e112 e212 e312
  rw [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num] at e001 e101 e201 e301 e012 e112 e212 e312
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination e001 + e101 + e201 + e301
  · linear_combination e012 + e112 + e212 + e312
  · linear_combination (1 / 2 : ℝ) * e101 - (1 / 2 : ℝ) * e001
  · linear_combination (1 / 2 : ℝ) * e101 - (1 / 2 : ℝ) * e001 - (1 / 2 : ℝ) * e012 +
      (1 / 2 : ℝ) * e112
  · linear_combination (1 / 2 : ℝ) * e001 + (1 / 2 : ℝ) * e101

end

end Sphere.Work.M802
