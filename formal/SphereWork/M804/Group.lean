import SphereWork.M804.Ref

/-!
# M804：代表的完整群

坐标翻转 `diag(e, d, 1)`（`e, d = ±1`）恰为 `C₂ᵥ`，它们都保持代表。反过来，保持代表的
正交变换置换七个点，故保持点的和 `(6m - 1) e₃`，从而固定竖轴并保持高度；比较两个点的像
即知它是某个坐标翻转。轨道分拆为北极、高度 `-R` 的一对和高度 `m` 的四点。
坐标翻转及轨道计数的写法改编自已合并的 M320 证明。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M804
open Sphere Sphere.Tasks

/-! ## 坐标翻转 -/

def diagFun (e d : ℝ) : E → E := fun p => xyz (e * p 0) (d * p 1) (p 2)

def diagLM (e d : ℝ) : E →ₗ[ℝ] E where
  toFun := diagFun e d
  map_add' p q := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring

theorem diagLM_norm (e d : ℝ) (he : Sign e) (hd : Sign d) (p : E) :
    ‖diagLM e d p‖ = ‖p‖ := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hsq : ‖diagLM e d p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [xyz_eta p]
    change ⟪xyz (e * p 0) (d * p 1) (p 2), xyz (e * p 0) (d * p 1) (p 2)⟫ = _
    rw [inner_xyz, inner_xyz]
    linear_combination (p 0 * p 0) * he2 + (p 1 * p 1) * hd2
  nlinarith [norm_nonneg (diagLM e d p), norm_nonneg p]

def diagO (e d : ℝ) (he : Sign e) (hd : Sign d) : O :=
  (LinearIsometry.mk (diagLM e d) (diagLM_norm e d he hd)).toLinearIsometryEquiv rfl

theorem diagO_coe (e d : ℝ) (he : Sign e) (hd : Sign d) :
    (diagO e d he hd : E → E) = diagFun e d := rfl

def perm11 : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def perm1m : Fin 7 → Fin 7 := ![0, 2, 1, 5, 6, 3, 4]
def permm1 : Fin 7 → Fin 7 := ![0, 1, 2, 6, 5, 4, 3]
def perm_mm : Fin 7 → Fin 7 := ![0, 2, 1, 4, 3, 6, 5]

theorem diag_11 (i : Fin 7) : diagFun 1 1 (ref i) = ref (perm11 i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [diagFun, perm11, ref0, ref1, ref2, ref3, ref4, ref5, ref6, xyz]

theorem diag_1m (i : Fin 7) : diagFun 1 (-1) (ref i) = ref (perm1m i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [diagFun, perm1m, ref0, ref1, ref2, ref3, ref4, ref5, ref6, xyz]

theorem diag_m1 (i : Fin 7) : diagFun (-1) 1 (ref i) = ref (permm1 i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [diagFun, permm1, ref0, ref1, ref2, ref3, ref4, ref5, ref6, xyz]

theorem diag_mm (i : Fin 7) : diagFun (-1) (-1) (ref i) = ref (perm_mm i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [diagFun, perm_mm, ref0, ref1, ref2, ref3, ref4, ref5, ref6, xyz]

theorem diag_preserves (e d : ℝ) (he : Sign e) (hd : Sign d) :
    Preserves ref (diagFun e d) := by
  have hsub : diagFun e d '' Set.range ref ⊆ Set.range ref := by
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩; rw [diag_11 i]; exact ⟨perm11 i, rfl⟩
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩; rw [diag_1m i]; exact ⟨perm1m i, rfl⟩
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩; rw [diag_m1 i]; exact ⟨permm1 i, rfl⟩
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩; rw [diag_mm i]; exact ⟨perm_mm i, rfl⟩
  have hge : (Set.range ref).ncard ≤ (diagFun e d '' Set.range ref).ncard := by
    rw [← diagO_coe e d he hd, Set.ncard_image_of_injective _ (diagO e d he hd).injective]
  exact Set.eq_of_subset_of_ncard_le hsub hge (Set.finite_range ref)

theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

theorem mem_C2v_iff (g : E → E) :
    g ∈ C2v ↔ ∃ e d : ℝ, Sign e ∧ Sign d ∧ g = diagFun e d := by
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    rcases fin2_cases j with rfl | rfl
    · refine ⟨1, s, Or.inl rfl, hs, ?_⟩
      funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz]
    · refine ⟨-1, -s, Or.inr rfl, ?_, ?_⟩
      · rcases hs with rfl | rfl <;> simp [Sign]
      · funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz, Real.cos_pi, Real.sin_pi]
  · rintro ⟨e, d, he, hd, rfl⟩
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl
    · refine ⟨0, 1, Or.inl rfl, ?_⟩
      funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz]
    · refine ⟨0, -1, Or.inr rfl, ?_⟩
      funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz]
    · refine ⟨1, -1, Or.inr rfl, ?_⟩
      funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz, Real.cos_pi, Real.sin_pi]
    · refine ⟨1, 1, Or.inl rfl, ?_⟩
      funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz, Real.cos_pi, Real.sin_pi]

/-! ## 半转轴与一固定点镜面 -/

theorem halfTurn_e3 : halfTurn (xyz 0 0 1) = diagFun (-1) (-1) := by
  funext p
  rw [halfTurn, ip, xyz_eta p]
  ext k; fin_cases k
  · simp [diagFun, xyz]
  · simp [diagFun, xyz]
  · simp [diagFun, xyz]; ring

theorem reflection_e2 : reflection (xyz 0 1 0) = diagFun 1 (-1) := by
  funext p
  rw [reflection, ip, xyz_eta p]
  ext k; fin_cases k
  · simp [diagFun, xyz]
  · simp [diagFun, xyz]; ring
  · simp [diagFun, xyz]

theorem norm_e3 : ‖xyz 0 0 1‖ = 1 := norm_xyz_of_sq 0 0 1 (by norm_num)
theorem norm_e2 : ‖xyz 0 1 0‖ = 1 := norm_xyz_of_sq 0 1 0 (by norm_num)

theorem ref_axisHalf : HasAxisHalf ref :=
  ⟨xyz 0 0 1, norm_e3, by rw [halfTurn_e3]; exact diag_preserves _ _ (Or.inr rfl) (Or.inr rfl)⟩

theorem ref_fixed : fixed ref (xyz 0 1 0) = {ref 0} := by
  ext x
  simp only [fixed, Set.mem_ofPred_eq, Set.mem_singleton_iff, reflection_e2]
  constructor
  · rintro ⟨⟨i, rfl⟩, hx⟩
    rw [diag_1m] at hx
    have := ref_injective hx
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [perm1m] at this)
  · rintro rfl
    exact ⟨⟨0, rfl⟩, by rw [diag_1m]; rfl⟩

theorem ref_mirror1 : mirrorCount ref 1 :=
  ⟨xyz 0 1 0, ⟨norm_e2, by rw [reflection_e2]; exact diag_preserves _ _ (Or.inl rfl) (Or.inr rfl)⟩,
    by rw [ref_fixed, Set.ncard_singleton]⟩

/-! ## 完整群 -/

theorem ref_sum : ∑ i, ref i = (6 * tau7 - 1) • xyz 0 0 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ext k
  fin_cases k
  · simp [ref0, ref1, ref2, ref3, ref4, ref5, ref6, xyz]
  · simp [ref0, ref1, ref2, ref3, ref4, ref5, ref6, xyz]
  · simp [ref0, ref1, ref2, ref3, ref4, ref5, ref6, xyz]; ring

/-- 保持点集的正交变换置换各点。 -/
theorem perm_of_preserves (U : O) (hp : Preserves ref U) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ i, U (ref i) = ref (σ i) := by
  have hmem (i : Fin 7) : ∃ j, ref j = U (ref i) := by
    have : U (ref i) ∈ Set.range ref := by rw [← hp]; exact ⟨ref i, ⟨i, rfl⟩, rfl⟩
    exact this
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro i j hij
    have : U (ref i) = U (ref j) := by rw [← hf, ← hf, hij]
    exact ref_injective (U.injective this)
  have hbij := (Finite.injective_iff_bijective).mp hinj
  exact ⟨Equiv.ofBijective f hbij, fun i => (hf i).symm⟩

theorem fix_e3 (U : O) (hp : Preserves ref U) : U (xyz 0 0 1) = xyz 0 0 1 := by
  obtain ⟨σ, hσ⟩ := perm_of_preserves U hp
  have hsum : U (∑ i, ref i) = ∑ i, ref i := by
    rw [map_sum]
    simp_rw [hσ]
    exact Equiv.sum_comp σ ref
  rw [ref_sum, map_smul] at hsum
  have hne : (6 * tau7 - 1 : ℝ) ≠ 0 := by linarith [tau7_bounds.1]
  have := congrArg (fun v => (6 * tau7 - 1)⁻¹ • v) hsum
  simpa [smul_smul, inv_mul_cancel₀ hne] using this

theorem height_eq (U : O) (hU : U (xyz 0 0 1) = xyz 0 0 1) (p : E) :
    (U p) 2 = p 2 := by
  have h := U.inner_map_map p (xyz 0 0 1)
  rw [hU, ip, ip] at h
  simpa [xyz] using h

theorem eq_diagFun_of_actions (U : O) (e d : ℝ)
    (hU0 : U (xyz 0 0 1) = xyz 0 0 1)
    (hU1 : U (ref 1) = xyz 0 (d * hh) (-(1 - tau7)))
    (hU3 : U (ref 3) = xyz (e * ss) (d * hh) tau7) :
    (U : E → E) = diagFun e d := by
  have hR_e2 : ref 1 + (1 - tau7) • xyz 0 0 1 = hh • xyz 0 1 0 := by
    rw [ref1]; ext k; fin_cases k <;> simp [xyz]
  have hUe2 : U (xyz 0 1 0) = xyz 0 d 0 := by
    have h1 : hh • U (xyz 0 1 0) = hh • xyz 0 d 0 := by
      calc hh • U (xyz 0 1 0) = U (hh • xyz 0 1 0) := by rw [map_smul]
        _ = U (ref 1 + (1 - tau7) • xyz 0 0 1) := by rw [hR_e2]
        _ = U (ref 1) + (1 - tau7) • U (xyz 0 0 1) := by rw [map_add, map_smul]
        _ = hh • xyz 0 d 0 := by
          rw [hU1, hU0]; ext k; fin_cases k <;> simp [xyz]
          ring
    have hsub : hh • (U (xyz 0 1 0) - xyz 0 d 0) = 0 := by rw [smul_sub, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hh_pos.ne')
  have hM_e1 : ref 3 - hh • xyz 0 1 0 - tau7 • xyz 0 0 1 = ss • xyz 1 0 0 := by
    rw [ref3]; ext k; fin_cases k <;> simp [xyz]
  have hUe1 : U (xyz 1 0 0) = xyz e 0 0 := by
    have h1 : ss • U (xyz 1 0 0) = ss • xyz e 0 0 := by
      calc ss • U (xyz 1 0 0) = U (ss • xyz 1 0 0) := by rw [map_smul]
        _ = U (ref 3 - hh • xyz 0 1 0 - tau7 • xyz 0 0 1) := by rw [hM_e1]
        _ = U (ref 3) - hh • U (xyz 0 1 0) - tau7 • U (xyz 0 0 1) := by
          rw [map_sub, map_sub, map_smul, map_smul]
        _ = ss • xyz e 0 0 := by
          rw [hU3, hUe2, hU0]; ext k; fin_cases k <;> simp [xyz] <;> ring
    have hsub : ss • (U (xyz 1 0 0) - xyz e 0 0) = 0 := by rw [smul_sub, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ss_pos.ne')
  funext p
  have hdecomp : xyz (p 0) (p 1) (p 2) =
      p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
    ext k; fin_cases k <;> simp [xyz]
  conv_lhs => rw [xyz_eta p, hdecomp]
  rw [map_add, map_add, map_smul, map_smul, map_smul, hUe1, hUe2, hU0]
  ext k
  fin_cases k
  · simp [diagFun, xyz]; ring
  · simp [diagFun, xyz]; ring
  · simp [diagFun, xyz]

theorem height_ref (i : Fin 7) :
    ref i 2 = ![1, -(1 - tau7), -(1 - tau7), tau7, tau7, tau7, tau7] i := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fullGroup_ref : FullGroup ref = C2v := by
  ext g
  constructor
  · rintro ⟨⟨U, rfl⟩, hpres⟩
    rw [mem_C2v_iff]
    obtain ⟨σ, hσ⟩ := perm_of_preserves U hpres
    have hU0 := fix_e3 U hpres
    have hb := tau7_bounds
    -- 高度不变
    have hk1 : σ 1 = 1 ∨ σ 1 = 2 := by
      have h := height_eq U hU0 (ref 1)
      rw [hσ, height_ref, height_ref] at h
      rcases fin7_cases (σ 1) with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
        (rw [h1] at h ⊢; simp at h ⊢) <;> linarith
    have hk3 : σ 3 = 3 ∨ σ 3 = 4 ∨ σ 3 = 5 ∨ σ 3 = 6 := by
      have h := height_eq U hU0 (ref 3)
      rw [hσ, height_ref, height_ref] at h
      rcases fin7_cases (σ 3) with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
        (rw [h1] at h ⊢; simp at h ⊢)
      linarith
    have h13 : ⟪ref (σ 3), ref (σ 1)⟫ = tau7 := by
      rw [← hσ, ← hσ, U.inner_map_map, ip_ref]; simp [refGram]
    have bad : ∀ i j : Fin 7, ⟪ref i, ref j⟫ = 2 * tau7 - 1 → σ 3 = i → σ 1 = j → False := by
      intro i j hij h3 h1
      rw [h3, h1, hij] at h13
      linarith
    rcases hk1 with h1 | h1 <;> rcases hk3 with h3 | h3 | h3 | h3
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, eq_diagFun_of_actions U 1 1 hU0
        (by rw [hσ, h1, ref1]; simp) (by rw [hσ, h3, ref3]; simp)⟩
    · exact (bad 4 1 (by rw [ip_ref]; simp [refGram]) h3 h1).elim
    · exact (bad 5 1 (by rw [ip_ref]; simp [refGram]) h3 h1).elim
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, eq_diagFun_of_actions U (-1) 1 hU0
        (by rw [hσ, h1, ref1]; simp) (by rw [hσ, h3, ref6]; simp)⟩
    · exact (bad 3 2 (by rw [ip_ref]; simp [refGram]) h3 h1).elim
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, eq_diagFun_of_actions U (-1) (-1) hU0
        (by rw [hσ, h1, ref2]; simp) (by rw [hσ, h3, ref4]; simp)⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, eq_diagFun_of_actions U 1 (-1) hU0
        (by rw [hσ, h1, ref2]; simp) (by rw [hσ, h3, ref5]; simp)⟩
    · exact (bad 6 2 (by rw [ip_ref]; simp [refGram]) h3 h1).elim
  · intro hg
    rw [mem_C2v_iff] at hg
    rcases hg with ⟨e, d, he, hd, rfl⟩
    exact ⟨⟨diagO e d he hd, diagO_coe e d he hd⟩, diag_preserves e d he hd⟩

/-! ## 轨道 -/

theorem mem_fullGroup (e d : ℝ) (he : Sign e) (hd : Sign d) : diagFun e d ∈ FullGroup ref := by
  rw [fullGroup_ref, mem_C2v_iff]; exact ⟨e, d, he, hd, rfl⟩

theorem diag_apply (e d : ℝ) (he : Sign e) (hd : Sign d) (i : Fin 7) :
    ∃ j, diagFun e d (ref i) = ref j ∧
      j ∈ ({perm11 i, perm1m i, permm1 i, perm_mm i} : Set (Fin 7)) := by
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl
  · exact ⟨_, diag_11 i, by simp⟩
  · exact ⟨_, diag_1m i, by simp⟩
  · exact ⟨_, diag_m1 i, by simp⟩
  · exact ⟨_, diag_mm i, by simp⟩

theorem orbit_ref (i : Fin 7) :
    orbit (FullGroup ref) (ref i) =
      ref '' ({perm11 i, perm1m i, permm1 i, perm_mm i} : Set (Fin 7)) := by
  ext q
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [fullGroup_ref, mem_C2v_iff] at hg
    obtain ⟨e, d, he, hd, rfl⟩ := hg
    obtain ⟨j, hj, hjm⟩ := diag_apply e d he hd i
    exact ⟨j, hjm, hj.symm⟩
  · rintro ⟨j, hj, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨_, mem_fullGroup 1 1 (Or.inl rfl) (Or.inl rfl), diag_11 i⟩
    · exact ⟨_, mem_fullGroup 1 (-1) (Or.inl rfl) (Or.inr rfl), diag_1m i⟩
    · exact ⟨_, mem_fullGroup (-1) 1 (Or.inr rfl) (Or.inl rfl), diag_m1 i⟩
    · exact ⟨_, mem_fullGroup (-1) (-1) (Or.inr rfl) (Or.inr rfl), diag_mm i⟩

theorem orbit_card (i : Fin 7) :
    (orbit (FullGroup ref) (ref i)).ncard =
      (({perm11 i, perm1m i, permm1 i, perm_mm i} : Finset (Fin 7))).card := by
  rw [orbit_ref, ← Set.ncard_coe_finset, Finset.coe_insert, Finset.coe_insert,
    Finset.coe_insert, Finset.coe_singleton,
    Set.ncard_image_of_injective _ ref_injective]

theorem orbitSizes_ref : OrbitSizes ref (FullGroup ref) [1, 2, 4] := by
  let p : Fin 3 → E := ![ref 0, ref 1, ref 3]
  have hmem (k : Fin 7) (i : Fin 3) :
      ref k ∈ orbit (FullGroup ref) (p i) ↔
        (i = 0 ∧ k = 0) ∨ (i = 1 ∧ (k = 1 ∨ k = 2)) ∨
          (i = 2 ∧ (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6)) := by
    have e0 : p 0 = ref 0 := rfl
    have e1 : p 1 = ref 1 := rfl
    have e2 : p 2 = ref 3 := rfl
    fin_cases i
    · simp only [Fin.zero_eta, e0, orbit_ref, Set.mem_image, ref_eq_iff]
      rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [perm11, perm1m, permm1, perm_mm]
    · simp only [Fin.mk_one, e1, orbit_ref, Set.mem_image, ref_eq_iff]
      rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [perm11, perm1m, permm1, perm_mm]
    · simp only [Fin.reduceFinMk, e2, orbit_ref, Set.mem_image, ref_eq_iff]
      rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [perm11, perm1m, permm1, perm_mm]
  refine ⟨p, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨⟨0, rfl⟩, ?_⟩
      change (orbit (FullGroup ref) (ref 0)).ncard = 1
      rw [orbit_card]; decide
    · refine ⟨⟨1, rfl⟩, ?_⟩
      change (orbit (FullGroup ref) (ref 1)).ncard = 2
      rw [orbit_card]; decide
    · refine ⟨⟨3, rfl⟩, ?_⟩
      change (orbit (FullGroup ref) (ref 3)).ncard = 4
      rw [orbit_card]; decide
  · rintro x ⟨k, rfl⟩
    have huniq (i₀ : Fin 3) (h₀ : ref k ∈ orbit (FullGroup ref) (p i₀))
        (hdec : ∀ j : Fin 3, ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ (k = 1 ∨ k = 2)) ∨
          (j = 2 ∧ (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6))) → j = i₀) :
        ∃! i : Fin 3, ref k ∈ orbit (FullGroup ref) (p i) :=
      ⟨i₀, h₀, fun j hj => hdec j ((hmem k j).mp hj)⟩
    rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact huniq 0 ((hmem 0 0).mpr (by decide)) (by decide)
    · exact huniq 1 ((hmem 1 1).mpr (by decide)) (by decide)
    · exact huniq 1 ((hmem 2 1).mpr (by decide)) (by decide)
    · exact huniq 2 ((hmem 3 2).mpr (by decide)) (by decide)
    · exact huniq 2 ((hmem 4 2).mpr (by decide)) (by decide)
    · exact huniq 2 ((hmem 5 2).mpr (by decide)) (by decide)
    · exact huniq 2 ((hmem 6 2).mpr (by decide)) (by decide)

theorem ref_type : HasType ref C2v [1, 2, 4] :=
  ⟨⟨LinearIsometryEquiv.refl ℝ E, fullGroup_ref⟩, orbitSizes_ref⟩

end Sphere.Work.M804
