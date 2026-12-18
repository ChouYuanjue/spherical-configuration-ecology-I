import SphereWork.M864.ColumnRank
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Conformal linear subspaces of `3 × 3` matrices have dimension at most one. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-- A skew endomorphism of `E = ℝ³` whose square is scalar must vanish. -/
lemma skew_eq_zero_of_sq_smul {K : E →ₗ[ℝ] E}
    (hskew : ∀ x y : E, ⟪K x, y⟫ + ⟪x, K y⟫ = 0)
    {ν : ℝ} (hK2 : ∀ x : E, K (K x) = ν • x) : K = 0 := by
  classical
  have hdiag : ∀ y : E, ⟪K y, y⟫ = 0 := by
    intro y
    linarith [hskew y y, real_inner_comm y (K y)]
  have hnorm : ∀ x : E, ⟪K x, K x⟫ = -ν * ⟪x, x⟫ := by
    intro x
    have h := hskew x (K x)
    rw [hK2 x, real_inner_smul_right] at h
    linarith
  have hνle : ν ≤ 0 := by
    by_contra hgt
    push_neg at hgt
    let x0 : E := basis3 0
    have hx0 : x0 ≠ 0 := by
      intro h
      have := congrArg (fun v : E => v 0) h
      simp [x0, basis3, xyz] at this
    have hpos : 0 < ⟪x0, x0⟫ := by
      rw [real_inner_self_eq_norm_sq]
      have : 0 < ‖x0‖ := norm_pos_iff.mpr hx0
      positivity
    have hk := hnorm x0
    have hknonneg : 0 ≤ ⟪K x0, K x0⟫ := real_inner_self_nonneg
    nlinarith
  by_contra hKne
  have hνneg : ν < 0 := lt_of_le_of_ne hνle (by
    intro hν0
    apply hKne
    apply LinearMap.ext
    intro x
    have hk := hnorm x
    rw [hν0, neg_zero, zero_mul] at hk
    exact inner_self_eq_zero.mp hk)
  let s : ℝ := Real.sqrt (-ν)
  have hs : s ≠ 0 := by
    have : 0 < -ν := by linarith
    exact (Real.sqrt_pos.mpr this).ne'
  have hsq : s * s = -ν := Real.mul_self_sqrt (by linarith)
  let Q : E →ₗ[ℝ] E := s⁻¹ • K
  have hdiagQ : ∀ y : E, ⟪Q y, y⟫ = 0 := by
    intro y
    simp only [Q, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul]
    rw [hdiag y, mul_zero]
  have hQskewMat : (linMat Q)ᵀ = -linMat Q := by
    ext i j
    have h := linMat_skew_of_quad_zero Q hdiagQ i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linarith
  have hQn : ∀ y : E, ⟪Q y, Q y⟫ = ⟪y, y⟫ := by
    intro y
    have hk := hnorm y
    have hcoef : s⁻¹ * s⁻¹ * (-ν) = 1 := by
      rw [show -ν = s * s from hsq.symm]
      field_simp [hs]
    simp only [Q, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      smul_eq_mul]
    calc
      s⁻¹ * (s⁻¹ * ⟪K y, K y⟫) = s⁻¹ * (s⁻¹ * (-ν * ⟪y, y⟫)) := by rw [hk]
      _ = (s⁻¹ * s⁻¹ * (-ν)) * ⟪y, y⟫ := by ring
      _ = ⟪y, y⟫ := by rw [hcoef, one_mul]
  have horthM := linMat_orth_of_quad_eq Q hQn
  exact mat_orth_skew_impossible (linMat Q) hQskewMat horthM

/-- Matrix-to-endomorphism identification `Mat3 ≃ₗ End(E)`. -/
def matEnd : Mat3 ≃ₗ[ℝ] (E →ₗ[ℝ] E) :=
  (Matrix.toLpLin 2 2 : Mat3 ≃ₗ[ℝ] (E →ₗ[ℝ] E))

@[simp] lemma matEnd_apply (A : Mat3) : matEnd A = Matrix.toEuclideanLin A := rfl
@[simp] lemma matEnd_add (A B : Mat3) : matEnd (A + B) = matEnd A + matEnd B := by
  simp [matEnd]
@[simp] lemma matEnd_zero : matEnd (0 : Mat3) = 0 := by simp [matEnd]
@[simp] lemma matEnd_mul (A B : Mat3) : matEnd (A * B) = (matEnd A).comp (matEnd B) := by
  simp [matEnd]
@[simp] lemma matEnd_one : matEnd (1 : Mat3) = LinearMap.id := by
  simp [matEnd]
@[simp] lemma matEnd_smul (c : ℝ) (A : Mat3) : matEnd (c • A) = c • matEnd A := by
  simp [matEnd]
@[simp] lemma matEnd_transpose_adjoint (A : Mat3) :
    matEnd Aᵀ = (matEnd A).adjoint := by
  have h : A.conjTranspose = Aᵀ := by ext i j; simp
  change Matrix.toEuclideanLin Aᵀ = (Matrix.toEuclideanLin A).adjoint
  rw [← h]
  exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

/-- Inner-product form of a conformal matrix identity. -/
lemma inner_matEnd_conformal {A : Mat3} {c : ℝ} (hA : Aᵀ * A = c • (1 : Mat3))
    (x y : E) : ⟪matEnd A x, matEnd A y⟫ = c * ⟪x, y⟫ := by
  have h := congrArg matEnd hA
  rw [matEnd_mul, matEnd_transpose_adjoint, matEnd_smul, matEnd_one] at h
  have hx := congrArg (fun f : E →ₗ[ℝ] E => f x) h
  calc
    ⟪matEnd A x, matEnd A y⟫ = ⟪((matEnd A).adjoint.comp (matEnd A)) x, y⟫ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    _ = ⟪(c • LinearMap.id) x, y⟫ := by rw [hx]
    _ = c * ⟪x, y⟫ := by simp [real_inner_smul_left]

lemma adjoint_add_aux (A B : E →ₗ[ℝ] E) :
    (A + B).adjoint = A.adjoint + B.adjoint := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  simp only [LinearMap.adjoint_inner_left, LinearMap.add_apply, inner_add_left,
    inner_add_right]

/-- A linear subspace of real `3 × 3` matrices all of whose elements satisfy
`Aᵀ A = c I` has dimension at most one. -/
lemma finrank_conformal_subspace_le_one (W : Submodule ℝ Mat3)
    (hW : ∀ A ∈ W, ∃ c : ℝ, Aᵀ * A = c • (1 : Mat3)) :
    Module.finrank ℝ W ≤ 1 := by
  classical
  by_cases hbot : W = ⊥
  · rw [hbot, finrank_bot]; decide
  obtain ⟨A0, hA0W, hA0ne⟩ : ∃ A ∈ W, A ≠ 0 := by
    by_contra! h
    exact hbot ((Submodule.eq_bot_iff W).mpr (fun A hA => h A hA))
  obtain ⟨c0, hc0⟩ := hW A0 hA0W
  let T0 : E →ₗ[ℝ] E := matEnd A0
  have hT0ne : T0 ≠ 0 := by
    intro h
    apply hA0ne
    apply matEnd.injective
    simpa [T0] using h
  have hT0conf : ∀ x y : E, ⟪T0 x, T0 y⟫ = c0 * ⟪x, y⟫ :=
    inner_matEnd_conformal hc0
  have hc0_ne : c0 ≠ 0 := by
    intro hc
    apply hT0ne
    apply LinearMap.ext
    intro x
    have h := hT0conf x x
    rw [hc, zero_mul] at h
    exact inner_self_eq_zero.mp h
  have hinj : Function.Injective T0 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h := hT0conf x x
    rw [hx, inner_zero_left] at h
    have hxx : ⟪x, x⟫ = 0 := by
      have := (mul_eq_zero.mp h.symm).resolve_left hc0_ne
      exact this
    exact inner_self_eq_zero.mp hxx
  let e0 : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo T0 hinj
  let Q : E →ₗ[ℝ] E := e0.symm.toLinearMap
  have hQT0 : ∀ x : E, Q (T0 x) = x := by
    intro x
    change e0.symm (e0 x) = x
    exact e0.symm_apply_apply x
  have htop : W ≤ Submodule.span ℝ ({A0} : Set Mat3) := by
    intro B hBW
    obtain ⟨cB, hcB⟩ := hW B hBW
    obtain ⟨cAB, hcAB⟩ := hW (A0 + B) (W.add_mem hA0W hBW)
    let TB : E →ₗ[ℝ] E := matEnd B
    have hTBconf : ∀ x y : E, ⟪TB x, TB y⟫ = cB * ⟪x, y⟫ :=
      inner_matEnd_conformal hcB
    have hABC : ∀ x y : E, ⟪(T0 + TB) x, (T0 + TB) y⟫ = cAB * ⟪x, y⟫ := by
      have hmat : (A0 + B)ᵀ * (A0 + B) = cAB • (1 : Mat3) := hcAB
      have h := inner_matEnd_conformal hmat
      have hm : matEnd (A0 + B) = T0 + TB := by
        rw [matEnd_add]
      intro x y
      rw [← hm]
      exact h x y
    let S : E →ₗ[ℝ] E := Q.comp TB
    have hTB_eq : TB = T0.comp S := by
      apply LinearMap.ext
      intro x
      have h := e0.apply_symm_apply (TB x)
      simp only [S, LinearMap.comp_apply, Q, T0] at h ⊢
      exact h.symm
    have hSconf : ∀ x y : E, ⟪S x, S y⟫ = (cB / c0) * ⟪x, y⟫ := by
      intro x y
      have h := hTBconf x y
      rw [hTB_eq] at h
      simp only [LinearMap.comp_apply] at h
      have h0 := hT0conf (S x) (S y)
      rw [h0] at h
      field_simp [hc0_ne]
      linarith
    have hScross : ∀ x y : E, ⟪S x, y⟫ + ⟪x, S y⟫ =
        ((cAB - c0 - cB) / c0) * ⟪x, y⟫ := by
      intro x y
      have h := hABC x y
      -- expand directly
      have expand : ⟪(T0 + TB) x, (T0 + TB) y⟫ =
          ⟪T0 x, T0 y⟫ + ⟪T0 x, TB y⟫ + ⟪TB x, T0 y⟫ + ⟪TB x, TB y⟫ := by
        simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
        abel
      rw [expand, hT0conf x y, hTBconf x y] at h
      have h1 : ⟪T0 x, TB y⟫ = c0 * ⟪x, S y⟫ := by
        rw [hTB_eq]
        simp only [LinearMap.comp_apply]
        rw [hT0conf x (S y)]
      have h2 : ⟪TB x, T0 y⟫ = c0 * ⟪S x, y⟫ := by
        rw [hTB_eq]
        simp only [LinearMap.comp_apply]
        rw [hT0conf (S x) y]
      rw [h1, h2] at h
      have : c0 * (⟪x, S y⟫ + ⟪S x, y⟫) = (cAB - c0 - cB) * ⟪x, y⟫ := by
        linarith
      have hcomm : ⟪S x, y⟫ + ⟪x, S y⟫ = ⟪x, S y⟫ + ⟪S x, y⟫ := add_comm _ _
      rw [hcomm]
      field_simp [hc0_ne]
      linarith
    let lam : ℝ := (cAB - c0 - cB) / c0
    let c : ℝ := lam / 2
    let μ : ℝ := cB / c0
    let K : E →ₗ[ℝ] E := S - c • LinearMap.id
    have hKskew : ∀ x y : E, ⟪K x, y⟫ + ⟪x, K y⟫ = 0 := by
      intro x y
      have h := hScross x y
      have h2 : ⟪S x, y⟫ + ⟪x, S y⟫ = (2 * c) * ⟪x, y⟫ := by
        dsimp [c, lam]; rw [h]; ring
      have h3 : ⟪K x, y⟫ + ⟪x, K y⟫ =
          (⟪S x, y⟫ + ⟪x, S y⟫) - (2 * c) * ⟪x, y⟫ := by
        simp only [K, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          smul_eq_mul]
        ring
      rw [h3, h2]
      ring
    have hK2 : ∀ x : E, K (K x) = (c^2 - μ) • x := by
      have hS2 : ∀ z : E, S (S z) = (2 * c) • S z - μ • z := by
        intro z
        apply ext_inner_right ℝ
        intro y
        have h1 := hScross (S z) y
        have h2 := hSconf z y
        rw [h2] at h1
        have h3 : ⟪(2 * c) • S z - μ • z, y⟫ = (2 * c) * ⟪S z, y⟫ - μ * ⟪z, y⟫ := by
          simp [real_inner_smul_left, inner_sub_left]
        rw [h3]
        dsimp [c, lam, μ] at h1 ⊢
        have h2c : 2 * ((cAB - c0 - cB) / c0 / 2) = (cAB - c0 - cB) / c0 := by ring
        rw [h2c]
        linarith
      intro x
      have hmapK : K x = S x - c • x := rfl
      have h3 : S (K x) = S (S x) - c • S x := by
        rw [hmapK, map_sub, map_smul]
      calc
        K (K x) = S (K x) - c • K x := rfl
        _ = (S (S x) - c • S x) - c • (S x - c • x) := by rw [h3]; rfl
        _ = S (S x) - (2 * c) • S x + (c^2) • x := by
              rw [smul_sub, smul_smul, pow_two]
              module
        _ = (2 * c) • S x - μ • x - (2 * c) • S x + (c^2) • x := by rw [hS2 x]
        _ = (c^2 - μ) • x := by
              rw [sub_smul]
              abel
    have hKzero : K = 0 := skew_eq_zero_of_sq_smul hKskew hK2
    have hSscalar : S = c • LinearMap.id := by
      apply LinearMap.ext
      intro x
      have h := congrArg (fun f : E →ₗ[ℝ] E => f x) hKzero
      simp only [K, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.zero_apply] at h
      exact sub_eq_zero.mp h
    have hBscalar : B = c • A0 := by
      apply matEnd.injective
      change TB = matEnd (c • A0)
      rw [matEnd_smul]
      change TB = c • T0
      rw [hTB_eq, hSscalar]
      apply LinearMap.ext
      intro x
      simp [LinearMap.comp_apply]
    rw [hBscalar]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton A0))
  have hspanle : Module.finrank ℝ W ≤ Module.finrank ℝ (Submodule.span ℝ ({A0} : Set Mat3)) :=
    Submodule.finrank_mono htop
  have hspan_eq : Module.finrank ℝ (Submodule.span ℝ ({A0} : Set Mat3)) = 1 := by
    simpa using finrank_span_singleton (K := ℝ) (V := Mat3) (v := A0) hA0ne
  omega

end Sphere.Proofs.M864Work
