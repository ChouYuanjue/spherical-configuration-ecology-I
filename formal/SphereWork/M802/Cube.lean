import SphereWork.M802.Block

/-!
# M802：八点时只能是立方体

两个正四面体之间有正交变换把顶点逐一对应：以两组标架的坐标定义线性映射，
由标架展开知它保持长度。扭转立方体在 `t = 0` 时第 0、2、5、7 点构成正四面体，
其余四点是它们的反点；八点构型若含正四面体及四个反顶点，则与之全等。
-/

noncomputable section
open scoped RealInnerProductSpace
open Real

namespace Sphere.Work.M802
open Sphere Sphere.Tasks

/-- 向量形式的标架展开。 -/
theorem vec_frame {A : Fin 4 → E} (hA : SimplexAt (d := 3) A) (x : E) :
    x = ⟪x, ef A 0⟫ • ef A 0 + ⟪x, ef A 1⟫ • ef A 1 + ⟪x, ef A 2⟫ • ef A 2 := by
  have e := ef_ef hA
  set y := x - (⟪x, ef A 0⟫ • ef A 0 + ⟪x, ef A 1⟫ • ef A 1 + ⟪x, ef A 2⟫ • ef A 2) with hy
  have yk (k : Fin 3) : ⟪y, ef A k⟫ = 0 := by
    rw [hy, inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, e, e, e]
    fin_cases k <;> simp
  have hyy : ⟪y, y⟫ = 0 := by rw [frame_parseval hA, yk, yk, yk]; ring
  have : y = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hyy
  rw [hy, sub_eq_zero] at this
  exact this

/-- 两个正四面体之间的正交变换。 -/
theorem simplex_congr {A T : Fin 4 → E} (hA : SimplexAt (d := 3) A)
    (hT : SimplexAt (d := 3) T) : ∃ Q : O, ∀ l, Q (A l) = T l := by
  let L : E →ₗ[ℝ] E :=
    { toFun := fun x => ⟪x, ef A 0⟫ • ef T 0 + ⟪x, ef A 1⟫ • ef T 1 + ⟪x, ef A 2⟫ • ef T 2
      map_add' := by
        intro x y
        simp only [inner_add_left, add_smul]
        abel
      map_smul' := by
        intro c x
        simp only [real_inner_smul_left, smul_add, smul_smul, RingHom.id_apply] }
  have eT := ef_ef hT
  have hnorm : ∀ x, ‖L x‖ = ‖x‖ := by
    intro x
    have h2 : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, frame_parseval hA x x]
      change ⟪⟪x, ef A 0⟫ • ef T 0 + ⟪x, ef A 1⟫ • ef T 1 + ⟪x, ef A 2⟫ • ef T 2,
        ⟪x, ef A 0⟫ • ef T 0 + ⟪x, ef A 1⟫ • ef T 1 + ⟪x, ef A 2⟫ • ef T 2⟫ = _
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, eT]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  let Li : E →ₗᵢ[ℝ] E := ⟨L, hnorm⟩
  refine ⟨Li.toLinearIsometryEquiv rfl, fun l => ?_⟩
  change ⟪A l, ef A 0⟫ • ef T 0 + ⟪A l, ef A 1⟫ • ef T 1 + ⟪A l, ef A 2⟫ • ef T 2 = T l
  conv_rhs => rw [vec_frame hT (T l)]
  rw [A_E hA, A_E hA, A_E hA, A_E hT, A_E hT, A_E hT]

/-! ## 立方体 -/

/-- 扭转立方体在零点处的一个正四面体。 -/
def Tq : Fin 4 → E := ![tc0 0, tc2 0, tc5 0, tc7 0]

theorem r_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
theorem h_pos : 0 < h := by simp only [h]; positivity

theorem tc_unit0 : ‖tc0 0‖ = 1 := by
  have e : ⟪tc0 0, tc0 0⟫ = 1 := by
    rw [ip]; simp only [tc0, xyz_apply0, xyz_apply1, xyz_apply2]; linear_combination hr + hh
  rw [real_inner_self_eq_norm_sq] at e; nlinarith [norm_nonneg (tc0 0)]
theorem tc_unit2 : ‖tc2 0‖ = 1 := by
  have e : ⟪tc2 0, tc2 0⟫ = 1 := by
    rw [ip]; simp only [tc2, xyz_apply0, xyz_apply1, xyz_apply2]; linear_combination hr + hh
  rw [real_inner_self_eq_norm_sq] at e; nlinarith [norm_nonneg (tc2 0)]
theorem tc_unit5 : ‖tc5 0‖ = 1 := by
  have e : ⟪tc5 0, tc5 0⟫ = 1 := by
    rw [ip]; simp only [tc5, xyz_apply0, xyz_apply1, xyz_apply2, sin_zero, cos_zero]
    linear_combination hr + hh
  rw [real_inner_self_eq_norm_sq] at e; nlinarith [norm_nonneg (tc5 0)]
theorem tc_unit7 : ‖tc7 0‖ = 1 := by
  have e : ⟪tc7 0, tc7 0⟫ = 1 := by
    rw [ip]; simp only [tc7, xyz_apply0, xyz_apply1, xyz_apply2, sin_zero, cos_zero]
    linear_combination hr + hh
  rw [real_inner_self_eq_norm_sq] at e; nlinarith [norm_nonneg (tc7 0)]

theorem Tq_simplex : SimplexAt (d := 3) Tq := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact tc_unit0
    · exact tc_unit2
    · exact tc_unit5
    · exact tc_unit7
  · have a := ip02 0
    have b := ip05 0
    have c := ip07 0
    have d := ip25 0
    have e := ip27 0
    have g := ip57 0
    simp only [sin_zero, mul_zero, zero_sub] at b c d e
    have a' : ⟪tc2 0, tc0 0⟫ = -1 / 3 := by rw [real_inner_comm]; exact a
    have b' : ⟪tc5 0, tc0 0⟫ = -1 / 3 := by rw [real_inner_comm, b]; norm_num
    have c' : ⟪tc7 0, tc0 0⟫ = -1 / 3 := by rw [real_inner_comm, c]; norm_num
    have d' : ⟪tc5 0, tc2 0⟫ = -1 / 3 := by rw [real_inner_comm, d]; norm_num
    have e' : ⟪tc7 0, tc2 0⟫ = -1 / 3 := by rw [real_inner_comm, e]; norm_num
    have g' : ⟪tc7 0, tc5 0⟫ = -1 / 3 := by rw [real_inner_comm]; exact g
    fin_cases i <;> fin_cases j <;> simp [Tq] at hij ⊢ <;> linarith

theorem neg6 : tc6 0 = -tc0 0 := by
  apply ext3 <;> simp [tc6, tc0, xyz_apply0, xyz_apply1, xyz_apply2]
theorem neg4 : tc4 0 = -tc2 0 := by
  apply ext3 <;> simp [tc4, tc2, xyz_apply0, xyz_apply1, xyz_apply2]
theorem neg3 : tc3 0 = -tc5 0 := by
  apply ext3 <;> simp [tc3, tc5, xyz_apply0, xyz_apply1, xyz_apply2]
theorem neg1 : tc1 0 = -tc7 0 := by
  apply ext3 <;> simp [tc1, tc7, xyz_apply0, xyz_apply1, xyz_apply2]

theorem tc0_injective : Function.Injective (twistedCube 0) := by
  have rp := r_pos
  have hp := h_pos
  intro i j hij
  have hz := congrArg (fun v : E => v 2) hij
  have hx := congrArg (fun v : E => v 0) hij
  have hy := congrArg (fun v : E => v 1) hij
  simp only at hz hx hy
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tw0, tw1, tw2, tw3, tw4,
      tw5, tw6, tw7, tc0, tc1, tc2, tc3, tc4, tc5, tc6, tc7, xyz_apply0, xyz_apply1, xyz_apply2,
      cos_zero, sin_zero, mul_one, mul_zero, neg_zero] at hz hx hy ⊢ <;>
    (exfalso; linarith)

/-- 第二部分：八点的单纯形分块只能是立方体。 -/
theorem eight_cube (hM801 : M801) (hM201 : M201) (hM202 : M202) {f : ℝ → ℝ} (hf : Spectrum f)
    {X : Points 8} (hc : Configuration X) (hst : Stationary f X) (hb : HasSimplexBlock X f) :
    shape X = shape (twistedCube 0) := by
  obtain ⟨A, hA, hsub, hrad⟩ := hb
  obtain ⟨m6, m7, m8, m9⟩ := (block_counts hM801 hM201 hM202 hf hc hst hA hsub hrad).2 rfl
  have neg_mem (c : Fin 10) (hm : mult X A c = 1) : ∃ b, X b = cand A c := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hm
    have : b ∈ Finset.univ.filter (fun j => X j = cand A c) := by rw [hb]; simp
    exact ⟨b, (Finset.mem_filter.mp this).2⟩
  obtain ⟨b0, hb0⟩ := neg_mem 6 m6
  obtain ⟨b1, hb1⟩ := neg_mem 7 m7
  obtain ⟨b2, hb2⟩ := neg_mem 8 m8
  obtain ⟨b3, hb3⟩ := neg_mem 9 m9
  obtain ⟨a0, ha0⟩ := hsub ⟨0, rfl⟩
  obtain ⟨a1, ha1⟩ := hsub ⟨1, rfl⟩
  obtain ⟨a2, ha2⟩ := hsub ⟨2, rfl⟩
  obtain ⟨a3, ha3⟩ := hsub ⟨3, rfl⟩
  obtain ⟨Q, hQ⟩ := simplex_congr hA Tq_simplex
  have qa (l : Fin 4) : Q.symm (Tq l) = A l := by rw [← hQ l, Q.symm_apply_apply]
  let ρ : Fin 8 → Fin 8 := ![a0, b3, a1, b2, b1, a2, b0, a3]
  have hρ (k : Fin 8) : X (ρ k) = Q.symm (twistedCube 0 k) := by
    fin_cases k
    · change X a0 = Q.symm (twistedCube 0 0); rw [tw0, ha0, ← qa 0]; rfl
    · change X b3 = Q.symm (twistedCube 0 1); rw [tw1, hb3, neg1, map_neg]
      change -A 3 = -(Q.symm (Tq 3)); rw [qa 3]
    · change X a1 = Q.symm (twistedCube 0 2); rw [tw2, ha1, ← qa 1]; rfl
    · change X b2 = Q.symm (twistedCube 0 3); rw [tw3, hb2, neg3, map_neg]
      change -A 2 = -(Q.symm (Tq 2)); rw [qa 2]
    · change X b1 = Q.symm (twistedCube 0 4); rw [tw4, hb1, neg4, map_neg]
      change -A 1 = -(Q.symm (Tq 1)); rw [qa 1]
    · change X a2 = Q.symm (twistedCube 0 5); rw [tw5, ha2, ← qa 2]; rfl
    · change X b0 = Q.symm (twistedCube 0 6); rw [tw6, hb0, neg6, map_neg]
      change -A 0 = -(Q.symm (Tq 0)); rw [qa 0]
    · change X a3 = Q.symm (twistedCube 0 7); rw [tw7, ha3, ← qa 3]; rfl
  have hinj : Function.Injective ρ := by
    intro k k' e
    have := congrArg X e
    rw [hρ, hρ] at this
    exact tc0_injective (Q.symm.injective this)
  have hbij : Function.Bijective ρ := Finite.injective_iff_bijective.mp hinj
  refine (shape_eq_iff _ _).mpr ⟨Q.symm, (Equiv.ofBijective ρ hbij).symm, fun i => ?_⟩
  rw [← hρ, Equiv.ofBijective_apply_symm_apply ρ hbij i]

end Sphere.Work.M802
