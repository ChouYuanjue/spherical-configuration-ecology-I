import SphereWork.M545.FBound

/-!
# M545：组合前的辅助结论

半转对称在全等下保持；全局极小在全等下保持；按上环标准化后 `Z_4 = τ Z_0`；
基准反棱柱 `inHalf (q+δ) 0 0 0` 是满足内积上界 `q+δ` 的构型。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

/-! ## 半转对称 -/

theorem halfTurn_conj' (Q : O) (v x : E) :
    Q (halfTurn v x) = halfTurn (Q v) (Q x) := by
  unfold halfTurn
  rw [map_sub, map_smul, Q.inner_map_map]

theorem hasHalfTurn_of_shape {X Z : Points 8} (h : shape X = shape Z) (hZ : HasHalfTurn Z) :
    HasHalfTurn X := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Z).mp h
  obtain ⟨u, hu, hpres⟩ := hZ
  refine ⟨Q u, by rw [Q.norm_map, hu], ?_⟩
  have hX : ∀ i, X i = Q (Z (σ i)) := hQ
  have hrange : Set.range X = Q '' Set.range Z := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨Z (σ i), ⟨σ i, rfl⟩, (hX i).symm⟩
    · rintro ⟨z, ⟨j, rfl⟩, rfl⟩; exact ⟨σ.symm j, by rw [hX, Equiv.apply_symm_apply]⟩
  unfold Preserves at hpres ⊢
  rw [hrange, Set.image_image]
  have e : (fun z => halfTurn (Q u) (Q z)) = fun z => Q (halfTurn u z) :=
    funext fun z => (halfTurn_conj' Q u z).symm
  rw [e, ← Set.image_image (g := Q) (f := halfTurn u), hpres]

theorem hasHalfTurn_of_sym {Z : Points 8} (h : ∀ i, Z i = tau (Z (i + 4))) : HasHalfTurn Z := by
  refine ⟨xyz 0 0 1, norm_xyz_of_sq 0 0 1 (by norm_num), ?_⟩
  unfold Preserves
  ext y
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    refine ⟨i + 4, ?_⟩
    rw [halfTurn_ez, h i, tau_tau]
  · rintro ⟨i, rfl⟩
    exact ⟨Z (i + 4), ⟨i + 4, rfl⟩, by rw [halfTurn_ez, ← h i]⟩

/-! ## 全局极小在全等下保持 -/

theorem minimum_shape {g : ℝ → ℝ} {X Y : Points 8} (hX : Minimum (dot g) X)
    (h : shape X = shape Y) : Minimum (dot g) Y := by
  obtain ⟨Q, σ, hY⟩ := (shape_eq_iff Y X).mp h.symm
  obtain ⟨⟨hinj, hnorm⟩, hmin⟩ := hX
  refine ⟨⟨fun i j hij => ?_, fun i => by rw [hY, Q.norm_map, hnorm]⟩, fun Z hZ => ?_⟩
  · rw [hY, hY] at hij
    exact σ.injective (hinj (Q.injective hij))
  · rw [← energy_shape g h]
    exact hmin Z hZ

/-! ## 标准化 -/

theorem nrm_04 {X : Points 8} (hX : ∀ j, ‖X j‖ = 1) (hs : sv X ≠ 0) (hd : dv X ≠ 0) :
    nrm X 4 = tau (nrm X 0) := by
  have h1 : sv X = ‖sv X‖ • f3v X := by
    unfold f3v; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs), one_smul]
  have h2 : dv X = ‖dv X‖ • f1v X := by
    unfold f1v; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd), one_smul]
  have o13 : ⟪f3v X, f1v X⟫ = 0 := by rw [real_inner_comm]; exact f1v_f3v hX
  have c1 := inner_cross_self_left (f3v X) (f1v X)
  have c2 := inner_cross_self_right (f3v X) (f1v X)
  have a1 : ⟪X 0 + X 4, f1v X⟫ = 0 := by
    rw [show X 0 + X 4 = sv X from rfl, h1, real_inner_smul_left, o13, mul_zero]
  have a2 : ⟪X 0 + X 4, cross (f3v X) (f1v X)⟫ = 0 := by
    rw [show X 0 + X 4 = sv X from rfl, h1, real_inner_smul_left, c1, mul_zero]
  have a3 : ⟪X 0 - X 4, f3v X⟫ = 0 := by
    rw [show X 0 - X 4 = dv X from rfl, h2, real_inner_smul_left, f1v_f3v hX, mul_zero]
  rw [inner_add_left] at a1 a2
  rw [inner_sub_left] at a3
  unfold nrm tau
  ext k; fin_cases k
  · simp only [xyz_apply0, Fin.zero_eta]; linarith
  · simp only [xyz_apply1, Fin.mk_one]; linarith
  · simp only [xyz_apply2, Fin.reduceFinMk]; linarith

/-! ## 基准反棱柱 -/

theorem base_unit {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) (i : Fin 8) :
    ‖inHalf (codeQ + δ) 0 0 0 i‖ = 1 := by
  have hq := q_bounds
  have hM : 0 ≤ codeQ + δ := by linarith
  have hz1 : (Real.sqrt (codeQ + δ)) ^ 2 ≤ 1 := by rw [Real.sq_sqrt hM]; linarith
  rw [inHalf_ring8]
  simp only [Real.exp_zero, mul_one, neg_zero]
  exact ring8_norm hz1 hz1 hz1 hz1 (Real.cos_sq_add_sin_sq _) i

theorem base_maxLe {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) :
    MaxLe (inHalf (codeQ + δ) 0 0 0) (codeQ + δ) := by
  have hq := q_bounds
  have hM : 0 ≤ codeQ + δ := by linarith
  have hz1 : (Real.sqrt (codeQ + δ) * Real.exp 0) ^ 2 ≤ 1 := by
    rw [Real.exp_zero, mul_one, Real.sq_sqrt hM]; linarith
  have hz1' : (Real.sqrt (codeQ + δ) * Real.exp (-0)) ^ 2 ≤ 1 := by
    rw [neg_zero]; exact hz1
  intro i j hij
  by_cases hA : isA i j
  · rcases hA with h | h
    · rw [h]; exact (inHalf_A hM hz1 hz1 hz1' hz1' i).le
    · rw [h, real_inner_comm]; exact (inHalf_A hM hz1 hz1 hz1' hz1' j).le
  · have := base_nonA hδ0 hδ i j hij hA
    linarith

theorem base_config {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) :
    Configuration (inHalf (codeQ + δ) 0 0 0) := by
  have hq := q_bounds
  exact ⟨inj_of_le (base_unit hδ0 hδ) (by linarith) (base_maxLe hδ0 hδ), base_unit hδ0 hδ⟩

end Sphere.Work.M545
