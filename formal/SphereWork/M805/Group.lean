import SphereWork.M805.Ref

/-!
# M805：代表的完整群

`D₂d` 由坐标翻转 `diag(e, d, 1)` 与 `(x, y, z) ↦ (e y, d x, -z)`（`e, d = ±1`）组成，
它们都保持代表。反过来，保持代表的正交变换置换八个点，因而保持二阶矩二次型
`Σ ⟪v, Pᵢ⟫² = 2(1 - A + 1 - B)(v₀² + v₁²) + 4(A + B) v₂²`；两个系数不等，故它把竖轴映到
自身，`U e₃ = ±e₃`。按高度比较两个点的像即知 `U` 属于上述八个映射之一。轨道为两个四点组。
坐标翻转与轨道计数的写法改编自已合并的 M320 证明（及 M804 的写法）。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M805
open Sphere Sphere.Tasks

/-! ## 八个映射 -/

def diagFun (e d : ℝ) : E → E := fun p => xyz (e * p 0) (d * p 1) (p 2)
def rotFun (e d : ℝ) : E → E := fun p => xyz (e * p 1) (d * p 0) (-p 2)

def diagLM (e d : ℝ) : E →ₗ[ℝ] E where
  toFun := diagFun e d
  map_add' p q := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring

def rotLM (e d : ℝ) : E →ₗ[ℝ] E where
  toFun := rotFun e d
  map_add' p q := by ext k; fin_cases k <;> simp [rotFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [rotFun, xyz] <;> ring

theorem sign_sq {e : ℝ} (he : Sign e) : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num

theorem diagLM_norm (e d : ℝ) (he : Sign e) (hd : Sign d) (p : E) : ‖diagLM e d p‖ = ‖p‖ := by
  have hsq : ‖diagLM e d p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [xyz_eta p]
    change ⟪xyz (e * p 0) (d * p 1) (p 2), xyz (e * p 0) (d * p 1) (p 2)⟫ = _
    rw [inner_xyz, inner_xyz]
    linear_combination (p 0 * p 0) * sign_sq he + (p 1 * p 1) * sign_sq hd
  nlinarith [norm_nonneg (diagLM e d p), norm_nonneg p]

theorem rotLM_norm (e d : ℝ) (he : Sign e) (hd : Sign d) (p : E) : ‖rotLM e d p‖ = ‖p‖ := by
  have hsq : ‖rotLM e d p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [xyz_eta p]
    change ⟪xyz (e * p 1) (d * p 0) (-p 2), xyz (e * p 1) (d * p 0) (-p 2)⟫ = _
    rw [inner_xyz, inner_xyz]
    linear_combination (p 1 * p 1) * sign_sq he + (p 0 * p 0) * sign_sq hd
  nlinarith [norm_nonneg (rotLM e d p), norm_nonneg p]

def diagO (e d : ℝ) (he : Sign e) (hd : Sign d) : O :=
  (LinearIsometry.mk (diagLM e d) (diagLM_norm e d he hd)).toLinearIsometryEquiv rfl
def rotO (e d : ℝ) (he : Sign e) (hd : Sign d) : O :=
  (LinearIsometry.mk (rotLM e d) (rotLM_norm e d he hd)).toLinearIsometryEquiv rfl

theorem diagO_coe (e d : ℝ) (he : Sign e) (hd : Sign d) :
    (diagO e d he hd : E → E) = diagFun e d := rfl
theorem rotO_coe (e d : ℝ) (he : Sign e) (hd : Sign d) :
    (rotO e d he hd : E → E) = rotFun e d := rfl

/-- 八个映射在下标上的作用。 -/
def permOf (k : Fin 8) : Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![0, 3, 2, 1, 6, 5, 4, 7], ![2, 1, 0, 3, 4, 7, 6, 5],
    ![2, 3, 0, 1, 6, 7, 4, 5], ![1, 0, 3, 2, 7, 6, 5, 4], ![3, 0, 1, 2, 7, 4, 5, 6],
    ![1, 2, 3, 0, 5, 6, 7, 4], ![3, 2, 1, 0, 5, 4, 7, 6]] k

/-- 第 `k` 个映射：前四个为坐标翻转，后四个为旋转反射型。 -/
def gOf (k : Fin 8) : E → E :=
  ![diagFun 1 1, diagFun 1 (-1), diagFun (-1) 1, diagFun (-1) (-1),
    rotFun 1 1, rotFun 1 (-1), rotFun (-1) 1, rotFun (-1) (-1)] k

theorem gOf_ref (k i : Fin 8) : gOf k (ref8 i) = ref8 (permOf k i) := by
  rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [gOf, permOf, diagFun, rotFun, ref0, ref1, ref2, ref3, ref4, ref5, ref6, ref7, xyz]

theorem gOf_iso (k : Fin 8) : ∃ U : O, (U : E → E) = gOf k := by
  rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨diagO 1 1 (Or.inl rfl) (Or.inl rfl), rfl⟩
  · exact ⟨diagO 1 (-1) (Or.inl rfl) (Or.inr rfl), rfl⟩
  · exact ⟨diagO (-1) 1 (Or.inr rfl) (Or.inl rfl), rfl⟩
  · exact ⟨diagO (-1) (-1) (Or.inr rfl) (Or.inr rfl), rfl⟩
  · exact ⟨rotO 1 1 (Or.inl rfl) (Or.inl rfl), rfl⟩
  · exact ⟨rotO 1 (-1) (Or.inl rfl) (Or.inr rfl), rfl⟩
  · exact ⟨rotO (-1) 1 (Or.inr rfl) (Or.inl rfl), rfl⟩
  · exact ⟨rotO (-1) (-1) (Or.inr rfl) (Or.inr rfl), rfl⟩

theorem gOf_preserves (k : Fin 8) : Preserves ref8 (gOf k) := by
  obtain ⟨U, hU⟩ := gOf_iso k
  have hsub : gOf k '' Set.range ref8 ⊆ Set.range ref8 := by
    rintro x ⟨y, ⟨i, rfl⟩, rfl⟩; rw [gOf_ref]; exact ⟨_, rfl⟩
  have hge : (Set.range ref8).ncard ≤ (gOf k '' Set.range ref8).ncard := by
    rw [← hU, Set.ncard_image_of_injective _ U.injective]
  exact Set.eq_of_subset_of_ncard_le hsub hge (Set.finite_range ref8)

theorem fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp

theorem mem_D2d_iff (g : E → E) : g ∈ D2d ↔ ∃ k, g = gOf k := by
  have c3 : Real.cos (3 * (Real.pi / 2)) = 0 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have s3 : Real.sin (3 * (Real.pi / 2)) = -1 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have c2 : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have s2 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have m3 : ((-1 : ℝ)) ^ 3 = -1 := by norm_num
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl
    · exact ⟨0, by funext p; ext k; fin_cases k <;> simp [turn, gOf, diagFun, xyz]⟩
    · exact ⟨1, by funext p; ext k; fin_cases k <;> simp [turn, gOf, diagFun, xyz]⟩
    · exact ⟨6, by funext p; ext k; fin_cases k <;> simp [turn, gOf, rotFun, xyz]⟩
    · exact ⟨4, by funext p; ext k; fin_cases k <;> simp [turn, gOf, rotFun, xyz]⟩
    · exact ⟨3, by funext p; ext k; fin_cases k <;> simp [turn, gOf, diagFun, xyz, c2, s2]⟩
    · exact ⟨2, by funext p; ext k; fin_cases k <;> simp [turn, gOf, diagFun, xyz, c2, s2]⟩
    · exact ⟨5, by funext p; ext k; fin_cases k <;> simp [turn, gOf, rotFun, xyz, c3, s3, m3]⟩
    · exact ⟨7, by funext p; ext k; fin_cases k <;> simp [turn, gOf, rotFun, xyz, c3, s3, m3]⟩
  · rintro ⟨k, rfl⟩
    rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 1, Or.inl rfl, by funext p; ext k; fin_cases k <;> simp [turn, gOf, diagFun, xyz]⟩
    · exact ⟨0, -1, Or.inr rfl,
        by funext p; ext k; fin_cases k <;> simp [turn, gOf, diagFun, xyz]⟩
    · exact ⟨2, -1, Or.inr rfl,
        by funext p; ext k; fin_cases k <;> simp [turn, gOf, diagFun, xyz, c2, s2]⟩
    · exact ⟨2, 1, Or.inl rfl,
        by funext p; ext k; fin_cases k <;> simp [turn, gOf, diagFun, xyz, c2, s2]⟩
    · exact ⟨1, -1, Or.inr rfl, by funext p; ext k; fin_cases k <;> simp [turn, gOf, rotFun, xyz]⟩
    · exact ⟨3, 1, Or.inl rfl,
        by funext p; ext k; fin_cases k <;> simp [turn, gOf, rotFun, xyz, c3, s3, m3]⟩
    · exact ⟨1, 1, Or.inl rfl, by funext p; ext k; fin_cases k <;> simp [turn, gOf, rotFun, xyz]⟩
    · exact ⟨3, -1, Or.inr rfl,
        by funext p; ext k; fin_cases k <;> simp [turn, gOf, rotFun, xyz, c3, s3, m3]⟩

/-! ## 完整群 -/

theorem perm_of_preserves (U : O) (hp : Preserves ref8 U) :
    ∃ σ : Equiv.Perm (Fin 8), ∀ i, U (ref8 i) = ref8 (σ i) := by
  have hmem (i : Fin 8) : ∃ j, ref8 j = U (ref8 i) := by
    have : U (ref8 i) ∈ Set.range ref8 := by rw [← hp]; exact ⟨ref8 i, ⟨i, rfl⟩, rfl⟩
    exact this
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro i j hij
    have : U (ref8 i) = U (ref8 j) := by rw [← hf, ← hf, hij]
    exact ref_injective (U.injective this)
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), fun i => (hf i).symm⟩

/-- 二阶矩二次型。 -/
theorem sm_ref (v : E) : ∑ i, ⟪v, ref8 i⟫ ^ 2 =
    2 * (pp ^ 2 + rr ^ 2) * (v 0 ^ 2 + v 1 ^ 2) + 4 * (qq ^ 2 + ww ^ 2) * v 2 ^ 2 := by
  rw [Fin.sum_univ_eight, ref0, ref1, ref2, ref3, ref4, ref5, ref6, ref7]
  simp only [ip, xyz_apply0, xyz_apply1, xyz_apply2]
  ring

theorem sm_invariant (U : O) (hp : Preserves ref8 U) (v : E) :
    ∑ i, ⟪U v, ref8 i⟫ ^ 2 = ∑ i, ⟪v, ref8 i⟫ ^ 2 := by
  obtain ⟨σ, hσ⟩ := perm_of_preserves U hp
  calc ∑ i, ⟪U v, ref8 i⟫ ^ 2 = ∑ i, ⟪U v, ref8 (σ i)⟫ ^ 2 :=
        (Equiv.sum_comp σ (fun i => ⟪U v, ref8 i⟫ ^ 2)).symm
    _ = ∑ i, ⟪U v, U (ref8 i)⟫ ^ 2 := by simp_rw [hσ]
    _ = ∑ i, ⟪v, ref8 i⟫ ^ 2 := by simp_rw [U.inner_map_map]

theorem axis_pm (U : O) (hp : Preserves ref8 U) :
    U (xyz 0 0 1) = xyz 0 0 1 ∨ U (xyz 0 0 1) = xyz 0 0 (-1) := by
  have h := sm_invariant U hp (xyz 0 0 1)
  rw [sm_ref, sm_ref] at h
  simp only [xyz_apply0, xyz_apply1, xyz_apply2] at h
  have hn : (U (xyz 0 0 1)) 0 ^ 2 + (U (xyz 0 0 1)) 1 ^ 2 + (U (xyz 0 0 1)) 2 ^ 2 = 1 := by
    have := U.norm_map (xyz 0 0 1)
    rw [norm_xyz_of_sq 0 0 1 (by norm_num)] at this
    have h2 : ‖U (xyz 0 0 1)‖ ^ 2 = 1 := by rw [this]; norm_num
    rw [← real_inner_self_eq_norm_sq, ip] at h2
    linarith
  have hc : 2 * (pp ^ 2 + rr ^ 2) ≠ 4 * (qq ^ 2 + ww ^ 2) := by
    rw [pp_sq, qq_sq]
    have h1 := rr_ww
    have h2 := ww_bounds.1
    have h3 := jq_bounds.1
    intro e; linarith
  have hz : (U (xyz 0 0 1)) 2 ^ 2 = 1 := by
    have : (1 - (U (xyz 0 0 1)) 2 ^ 2) * (2 * (pp ^ 2 + rr ^ 2) - 4 * (qq ^ 2 + ww ^ 2)) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd (by linarith) hc
  have h0 : (U (xyz 0 0 1)) 0 = 0 := by nlinarith [sq_nonneg ((U (xyz 0 0 1)) 1)]
  have h1 : (U (xyz 0 0 1)) 1 = 0 := by nlinarith [sq_nonneg ((U (xyz 0 0 1)) 0)]
  have : (U (xyz 0 0 1)) 2 = 1 ∨ (U (xyz 0 0 1)) 2 = -1 := by
    have : ((U (xyz 0 0 1)) 2 - 1) * ((U (xyz 0 0 1)) 2 + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases this with h2 | h2
  · left; rw [xyz_eta (U _), h0, h1, h2]
  · right; rw [xyz_eta (U _), h0, h1, h2]

theorem height_ref (i : Fin 8) :
    ref8 i 2 = ![qq, -qq, qq, -qq, ww, -ww, ww, -ww] i := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem height_map (U : O) (s : ℝ) (hU : U (xyz 0 0 1) = xyz 0 0 s) (hs : s ^ 2 = 1) (p : E) :
    (U p) 2 = s * p 2 := by
  have h := U.inner_map_map p (xyz 0 0 1)
  rw [hU, ip, ip] at h
  simp only [xyz_apply0, xyz_apply1, xyz_apply2] at h
  have h1 : (U p) 2 * s = p 2 := by linarith
  calc (U p) 2 = (U p) 2 * s ^ 2 := by rw [hs, mul_one]
    _ = ((U p) 2 * s) * s := by ring
    _ = s * p 2 := by rw [h1, mul_comm]

/-- 竖轴不动时的映射。 -/
theorem e1_dec : xyz 1 0 0 = pp⁻¹ • (ref8 0 - qq • xyz 0 0 1) := by
  have h := pp_pos.ne'
  rw [ref0]; ext k; fin_cases k <;> simp [xyz]
  field_simp

theorem e2_dec : xyz 0 1 0 = rr⁻¹ • (ref8 4 - ww • xyz 0 0 1) := by
  have h := rr_pos.ne'
  rw [ref4]; ext k; fin_cases k <;> simp [xyz]
  field_simp

theorem lin_ext (U : O) (a b c : E) (h1 : U (xyz 1 0 0) = a) (h2 : U (xyz 0 1 0) = b)
    (h3 : U (xyz 0 0 1) = c) (p : E) : U p = p 0 • a + p 1 • b + p 2 • c := by
  have hdec : xyz (p 0) (p 1) (p 2) = p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
    ext k; fin_cases k <;> simp [xyz]
  conv_lhs => rw [xyz_eta p, hdec]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]

/-- 竖轴不动时的映射。 -/
theorem eq_diag (U : O) (e d : ℝ) (hU0 : U (xyz 0 0 1) = xyz 0 0 1)
    (hA : U (ref8 0) = xyz (e * pp) 0 qq) (hB : U (ref8 4) = xyz 0 (d * rr) ww) :
    (U : E → E) = diagFun e d := by
  have hp := pp_pos.ne'
  have hr := rr_pos.ne'
  have hUe1 : U (xyz 1 0 0) = xyz e 0 0 := by
    rw [e1_dec, map_smul, map_sub, map_smul, hA, hU0]
    ext k; fin_cases k <;> simp [xyz]
    field_simp
  have hUe2 : U (xyz 0 1 0) = xyz 0 d 0 := by
    rw [e2_dec, map_smul, map_sub, map_smul, hB, hU0]
    ext k; fin_cases k <;> simp [xyz]
    field_simp
  funext p
  rw [lin_ext U _ _ _ hUe1 hUe2 hU0 p]
  ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring

/-- 竖轴反向时的映射。 -/
theorem eq_rot (U : O) (e d : ℝ) (hU0 : U (xyz 0 0 1) = xyz 0 0 (-1))
    (hA : U (ref8 0) = xyz 0 (d * pp) (-qq)) (hB : U (ref8 4) = xyz (e * rr) 0 (-ww)) :
    (U : E → E) = rotFun e d := by
  have hp := pp_pos.ne'
  have hr := rr_pos.ne'
  have hUe1 : U (xyz 1 0 0) = xyz 0 d 0 := by
    rw [e1_dec, map_smul, map_sub, map_smul, hA, hU0]
    ext k; fin_cases k <;> simp [xyz]
    field_simp
  have hUe2 : U (xyz 0 1 0) = xyz e 0 0 := by
    rw [e2_dec, map_smul, map_sub, map_smul, hB, hU0]
    ext k; fin_cases k <;> simp [xyz]
    field_simp
  funext p
  rw [lin_ext U _ _ _ hUe1 hUe2 hU0 p]
  ext k; fin_cases k <;> simp [rotFun, xyz] <;> ring

theorem fullGroup_ref : FullGroup ref8 = D2d := by
  ext g
  constructor
  · rintro ⟨⟨U, rfl⟩, hpres⟩
    rw [mem_D2d_iff]
    obtain ⟨σ, hσ⟩ := perm_of_preserves U hpres
    have hq := qq_pos
    have hw := ww_pos
    have hqw : qq ≠ ww := by
      intro e; have := ww_bounds; have := qq_sq; have := jq_bounds; nlinarith
    rcases axis_pm U hpres with h3 | h3
    · have hh := height_map U 1 h3 (by norm_num)
      have k0 : σ 0 = 0 ∨ σ 0 = 2 := by
        have h := hh (ref8 0)
        rw [hσ, height_ref, height_ref] at h
        rcases fin8_cases (σ 0) with e | e | e | e | e | e | e | e <;> rw [e] at h ⊢ <;>
          simp at h ⊢ <;> first | linarith | exact absurd h.symm hqw
      have k4 : σ 4 = 4 ∨ σ 4 = 6 := by
        have h := hh (ref8 4)
        rw [hσ, height_ref, height_ref] at h
        rcases fin8_cases (σ 4) with e | e | e | e | e | e | e | e <;> rw [e] at h ⊢ <;>
          simp at h ⊢ <;> first | linarith | exact absurd h hqw
      rcases k0 with e0 | e0 <;> rcases k4 with e4 | e4
      · exact ⟨0, eq_diag U 1 1 h3 (by rw [hσ, e0, ref0]; simp) (by rw [hσ, e4, ref4]; simp)⟩
      · exact ⟨1, eq_diag U 1 (-1) h3 (by rw [hσ, e0, ref0]; simp) (by rw [hσ, e4, ref6]; simp)⟩
      · exact ⟨2, eq_diag U (-1) 1 h3 (by rw [hσ, e0, ref2]; simp) (by rw [hσ, e4, ref4]; simp)⟩
      · exact ⟨3, eq_diag U (-1) (-1) h3 (by rw [hσ, e0, ref2]; simp)
          (by rw [hσ, e4, ref6]; simp)⟩
    · have hh := height_map U (-1) h3 (by norm_num)
      have k0 : σ 0 = 1 ∨ σ 0 = 3 := by
        have h := hh (ref8 0)
        rw [hσ, height_ref, height_ref] at h
        rcases fin8_cases (σ 0) with e | e | e | e | e | e | e | e <;> rw [e] at h ⊢ <;>
          simp at h ⊢ <;> first | linarith | exact absurd h.symm hqw
      have k4 : σ 4 = 5 ∨ σ 4 = 7 := by
        have h := hh (ref8 4)
        rw [hσ, height_ref, height_ref] at h
        rcases fin8_cases (σ 4) with e | e | e | e | e | e | e | e <;> rw [e] at h ⊢ <;>
          simp at h ⊢ <;> first | linarith | exact absurd h hqw
      rcases k0 with e0 | e0 <;> rcases k4 with e4 | e4
      · exact ⟨6, eq_rot U (-1) 1 h3 (by rw [hσ, e0, ref1]; simp) (by rw [hσ, e4, ref5]; simp)⟩
      · exact ⟨4, eq_rot U 1 1 h3 (by rw [hσ, e0, ref1]; simp) (by rw [hσ, e4, ref7]; simp)⟩
      · exact ⟨7, eq_rot U (-1) (-1) h3 (by rw [hσ, e0, ref3]; simp)
          (by rw [hσ, e4, ref5]; simp)⟩
      · exact ⟨5, eq_rot U 1 (-1) h3 (by rw [hσ, e0, ref3]; simp) (by rw [hσ, e4, ref7]; simp)⟩
  · intro hg
    rw [mem_D2d_iff] at hg
    obtain ⟨k, rfl⟩ := hg
    obtain ⟨U, hU⟩ := gOf_iso k
    exact ⟨⟨U, hU⟩, gOf_preserves k⟩

/-! ## 四重旋转反射、四固定点镜面与轨道 -/

theorem turn_eq : turn (Real.pi / 2) 1 (-1) = gOf 6 := by
  funext p; ext k; fin_cases k <;> simp [turn, gOf, rotFun, xyz]

theorem ref_S4 : HasS4 ref8 := ⟨LinearIsometryEquiv.refl ℝ E, by
  rw [turn_eq]; exact gOf_preserves 6⟩

theorem reflection_e1 : reflection (xyz 1 0 0) = gOf 2 := by
  funext p
  rw [reflection, ip, xyz_eta p]
  ext k; fin_cases k
  · simp [gOf, diagFun, xyz]; ring
  · simp [gOf, diagFun, xyz]
  · simp [gOf, diagFun, xyz]

theorem ref_fixed : fixed ref8 (xyz 1 0 0) = ref8 '' ↑({1, 3, 4, 6} : Finset (Fin 8)) := by
  ext x
  simp only [fixed, Set.mem_ofPred_eq, reflection_e1, Set.mem_image, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, hx⟩
    rw [gOf_ref] at hx
    have := ref_injective hx
    rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [permOf] at this ⊢
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    rw [gOf_ref]
    rcases hi with rfl | rfl | rfl | rfl <;> rfl

theorem norm_e1 : ‖xyz 1 0 0‖ = 1 := norm_xyz_of_sq 1 0 0 (by norm_num)

theorem ref_mirror4 : mirrorCount ref8 4 :=
  ⟨xyz 1 0 0, ⟨norm_e1, by rw [reflection_e1]; exact gOf_preserves 2⟩, by
    rw [ref_fixed, Set.ncard_image_of_injective _ ref_injective, Set.ncard_coe_finset]
    decide⟩

theorem orbit_ref (i : Fin 8) :
    orbit (FullGroup ref8) (ref8 i) = ref8 '' ↑(Finset.univ.image (fun k => permOf k i)) := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [fullGroup_ref, mem_D2d_iff] at hg
    obtain ⟨k, rfl⟩ := hg
    exact ⟨permOf k i, by simp, (gOf_ref k i).symm⟩
  · rintro ⟨j, hj, rfl⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hj
    obtain ⟨k, rfl⟩ := hj
    exact ⟨gOf k, by rw [fullGroup_ref, mem_D2d_iff]; exact ⟨k, rfl⟩, gOf_ref k i⟩

theorem img0 : Finset.univ.image (fun k => permOf k 0) = {0, 1, 2, 3} := by decide
theorem img4 : Finset.univ.image (fun k => permOf k 4) = {4, 5, 6, 7} := by decide

theorem orbitSizes_ref : OrbitSizes ref8 (FullGroup ref8) [4, 4] := by
  let p : Fin 2 → E := ![ref8 0, ref8 4]
  have m0 (k : Fin 8) :
      ref8 k ∈ orbit (FullGroup ref8) (ref8 0) ↔ k ∈ ({0, 1, 2, 3} : Finset _) := by
    rw [orbit_ref, img0, Set.mem_image]
    constructor
    · rintro ⟨j, hj, e⟩; rw [← ref_injective e]; exact hj
    · intro hk; exact ⟨k, hk, rfl⟩
  have m4 (k : Fin 8) :
      ref8 k ∈ orbit (FullGroup ref8) (ref8 4) ↔ k ∈ ({4, 5, 6, 7} : Finset _) := by
    rw [orbit_ref, img4, Set.mem_image]
    constructor
    · rintro ⟨j, hj, e⟩; rw [← ref_injective e]; exact hj
    · intro hk; exact ⟨k, hk, rfl⟩
  refine ⟨p, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨⟨0, rfl⟩, ?_⟩
      change (orbit (FullGroup ref8) (ref8 0)).ncard = 4
      rw [orbit_ref, img0, Set.ncard_image_of_injective _ ref_injective, Set.ncard_coe_finset]
      decide
    · refine ⟨⟨4, rfl⟩, ?_⟩
      change (orbit (FullGroup ref8) (ref8 4)).ncard = 4
      rw [orbit_ref, img4, Set.ncard_image_of_injective _ ref_injective, Set.ncard_coe_finset]
      decide
  · rintro x ⟨k, rfl⟩
    have hmem (i : Fin 2) : ref8 k ∈ orbit (FullGroup ref8) (p i) ↔
        (i = 0 ∧ k ∈ ({0, 1, 2, 3} : Finset (Fin 8))) ∨
          (i = 1 ∧ k ∈ ({4, 5, 6, 7} : Finset (Fin 8))) := by
      fin_cases i
      · change ref8 k ∈ orbit _ (ref8 0) ↔ _; rw [m0]; simp
      · change ref8 k ∈ orbit _ (ref8 4) ↔ _; rw [m4]; simp
    have huniq (i₀ : Fin 2) (h₀ : ref8 k ∈ orbit (FullGroup ref8) (p i₀))
        (hdec : ∀ j : Fin 2, ((j = 0 ∧ k ∈ ({0, 1, 2, 3} : Finset (Fin 8))) ∨
          (j = 1 ∧ k ∈ ({4, 5, 6, 7} : Finset (Fin 8)))) → j = i₀) :
        ∃! i : Fin 2, ref8 k ∈ orbit (FullGroup ref8) (p i) :=
      ⟨i₀, h₀, fun j hj => hdec j ((hmem j).mp hj)⟩
    rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact huniq 0 ((hmem 0).mpr (by decide)) (by decide)
    · exact huniq 0 ((hmem 0).mpr (by decide)) (by decide)
    · exact huniq 0 ((hmem 0).mpr (by decide)) (by decide)
    · exact huniq 0 ((hmem 0).mpr (by decide)) (by decide)
    · exact huniq 1 ((hmem 1).mpr (by decide)) (by decide)
    · exact huniq 1 ((hmem 1).mpr (by decide)) (by decide)
    · exact huniq 1 ((hmem 1).mpr (by decide)) (by decide)
    · exact huniq 1 ((hmem 1).mpr (by decide)) (by decide)

theorem ref_type : HasType ref8 D2d [4, 4] :=
  ⟨⟨LinearIsometryEquiv.refl ℝ E, fullGroup_ref⟩, orbitSizes_ref⟩

end Sphere.Work.M805
