import SphereWork.M864.TangentKernel
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Abstract rank bounds for three linear maps `U → E` whose values are pairwise
orthogonal and whose squared norms satisfy the spectral linear relations. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-! ### Matrix helpers in the standard basis of `E` -/

/-- A real skew-symmetric `3 × 3` matrix cannot combine two quadratic forms to
the identity. -/
lemma mat_skew_quad_identity (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i j, A i j + A j i = 0)
    (hB : ∀ i j, B i j + B j i = 0)
    (η : ℝ)
    (h : η • (A * Aᵀ) + (1 - η) • (B * Bᵀ) = 1) : False := by
  classical
  have hA00 : A 0 0 = 0 := by linarith [hA 0 0]
  have hA11 : A 1 1 = 0 := by linarith [hA 1 1]
  have hA22 : A 2 2 = 0 := by linarith [hA 2 2]
  have hB00 : B 0 0 = 0 := by linarith [hB 0 0]
  have hB11 : B 1 1 = 0 := by linarith [hB 1 1]
  have hB22 : B 2 2 = 0 := by linarith [hB 2 2]
  have hA10 : A 1 0 = -A 0 1 := by linarith [hA 0 1]
  have hA20 : A 2 0 = -A 0 2 := by linarith [hA 0 2]
  have hA21 : A 2 1 = -A 1 2 := by linarith [hA 1 2]
  have hB10 : B 1 0 = -B 0 1 := by linarith [hB 0 1]
  have hB20 : B 2 0 = -B 0 2 := by linarith [hB 0 2]
  have hB21 : B 2 1 = -B 1 2 := by linarith [hB 1 2]
  have entry (i j : Fin 3) :
      η * (A * Aᵀ) i j + (1 - η) * (B * Bᵀ) i j =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    have := congrFun (congrFun h i) j
    simpa using this
  have h00 := entry 0 0
  have h11 := entry 1 1
  have h22 := entry 2 2
  have h01 := entry 0 1
  have h02 := entry 0 2
  have h12 := entry 1 2
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    hA00,hA11,hA22,hA10,hA20,hA21,hB00,hB11,hB22,hB10,hB20,hB21]
    at h00 h11 h22 h01 h02 h12
  set a := A 0 1
  set b := A 0 2
  set c := A 1 2
  set d := B 0 1
  set e := B 0 2
  set f := B 1 2
  let x : Fin 3 → ℝ := ![c, -b, a]
  let y : Fin 3 → ℝ := ![f, -e, d]
  have hS : η * (a^2 + b^2 + c^2) + (1 - η) * (d^2 + e^2 + f^2) = 3/2 := by
    ring_nf at h00 h11 h22 ⊢
    linarith only [h00,h11,h22]
  have hd0 : η * c^2 + (1 - η) * f^2 = 1/2 := by linarith only [hS,h00]
  have hd1 : η * a^2 + (1 - η) * d^2 = 1/2 := by linarith only [hS,h22]
  have hd2 : η * b^2 + (1 - η) * e^2 = 1/2 := by linarith only [hS,h11]
  have ho01 : η * (c * (-b)) + (1 - η) * (f * (-e)) = 0 := by linarith only [h01]
  have ho02 : η * (c * a) + (1 - η) * (f * d) = 0 := by linarith only [h02]
  have ho12 : η * ((-b) * a) + (1 - η) * ((-e) * d) = 0 := by linarith only [h12]
  have key : ∀ i j : Fin 3,
      η * x i * x j + (1 - η) * y i * y j =
        (if i = j then (1/2 : ℝ) else 0) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x, y] <;>
      linarith only [hd0,hd1,hd2,ho01,ho02,ho12]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun w => (∑ i, x i * w i, ∑ i, y i * w i)
      map_add' := by
        intro u v
        apply Prod.ext
        · change ∑ i, x i * (u i + v i) = ∑ i, x i * u i + ∑ i, x i * v i
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        · change ∑ i, y i * (u i + v i) = ∑ i, y i * u i + ∑ i, y i * v i
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      map_smul' := by
        intro r u
        apply Prod.ext
        · change ∑ i, x i * (r * u i) = r * ∑ i, x i * u i
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        · change ∑ i, y i * (r * u i) = r * ∑ i, y i * u i
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring) }
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hle : Module.finrank ℝ L.range ≤ 2 := by
    have h1 := Submodule.finrank_le L.range
    simpa [Module.finrank_prod, Module.finrank_self] using h1
  have hker : 0 < Module.finrank ℝ L.ker := by
    rw [Module.finrank_fin_fun] at hrank
    omega
  obtain ⟨w, hwne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  have hwmem : (w : Fin 3 → ℝ) ∈ L.ker := w.property
  have hwne : (w : Fin 3 → ℝ) ≠ 0 := by
    intro h
    exact hwne_sub (Subtype.ext h)
  have hw := LinearMap.mem_ker.mp hwmem
  have hwx : ∑ i, x i * (w : Fin 3 → ℝ) i = 0 := congrArg Prod.fst hw
  have hwy : ∑ i, y i * (w : Fin 3 → ℝ) i = 0 := congrArg Prod.snd hw
  have h0 : ∀ j : Fin 3, (1/2 : ℝ) * (w : Fin 3 → ℝ) j = 0 := by
    intro j
    have hcalc : η * (∑ i, x i * (w : Fin 3 → ℝ) i) * x j +
        (1 - η) * (∑ i, y i * (w : Fin 3 → ℝ) i) * y j =
        (1/2 : ℝ) * (w : Fin 3 → ℝ) j := by
      calc
        η * (∑ i, x i * (w : Fin 3 → ℝ) i) * x j +
            (1 - η) * (∑ i, y i * (w : Fin 3 → ℝ) i) * y j
            = (∑ i, η * (x i * (w : Fin 3 → ℝ) i)) * x j +
              (∑ i, (1 - η) * (y i * (w : Fin 3 → ℝ) i)) * y j := by
                rw [Finset.mul_sum, Finset.mul_sum]
            _ = (∑ i, η * (x i * (w : Fin 3 → ℝ) i) * x j) +
                (∑ i, (1 - η) * (y i * (w : Fin 3 → ℝ) i) * y j) := by
                rw [Finset.sum_mul, Finset.sum_mul]
            _ = ∑ i, (η * x i * x j + (1 - η) * y i * y j) * (w : Fin 3 → ℝ) i := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl (fun i _ => by ring)
            _ = ∑ i, (if i = j then (1/2 : ℝ) else 0) * (w : Fin 3 → ℝ) i := by
                exact Finset.sum_congr rfl (fun i _ => by rw [key i j])
            _ = (1/2 : ℝ) * (w : Fin 3 → ℝ) j := by simp
    rw [hwx,hwy] at hcalc
    simpa using hcalc.symm
  have hwzero : (w : Fin 3 → ℝ) = 0 := by
    funext j
    have h := h0 j
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact hwne hwzero

/-- A real `3 × 3` matrix cannot be both skew-symmetric and orthogonal. -/
lemma mat_orth_skew_impossible (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hskew : Qᵀ = -Q) (horth : Q * Qᵀ = 1) : False := by
  have hd := congrArg Matrix.det horth
  rw [Matrix.det_mul, hskew, Matrix.det_neg, Matrix.det_one] at hd
  norm_num at hd
  nlinarith [sq_nonneg (Matrix.det Q)]

/-! ### Coordinates of endomorphisms of `E` in the standard basis -/

/-- Matrix of a linear endomorphism of `E`, with row `i` the coordinates of
`h (basis3 i)`. -/
def linMat (h : E →ₗ[ℝ] E) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => h (basis3 i) j

lemma inner_basis3_left (x : E) (i : Fin 3) : ⟪basis3 i, x⟫ = x i := by
  rw [innerCoordinates3]
  fin_cases i <;> simp [basis3, xyz]

lemma inner_basis3_right (x : E) (i : Fin 3) : ⟪x, basis3 i⟫ = x i := by
  rw [innerCoordinates3]
  fin_cases i <;> simp [basis3, xyz]

lemma inner_basis3_basis3 (i j : Fin 3) :
    ⟪basis3 i, basis3 j⟫ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [inner_basis3_left]
  fin_cases i <;> fin_cases j <;> simp [basis3, xyz, Matrix.one_apply]

lemma inner_h_basis3 (h : E →ₗ[ℝ] E) (x : E) (j : Fin 3) :
    ⟪h x, basis3 j⟫ = h x j := inner_basis3_right (h x) j

lemma linMat_skew_of_quad_zero (f : E →ₗ[ℝ] E)
    (hq : ∀ y, ⟪f y, y⟫ = 0) : ∀ i j, linMat f i j + linMat f j i = 0 := by
  have hbilin : ∀ x y, ⟪f x, y⟫ + ⟪f y, x⟫ = 0 := by
    intro x y
    have hp := hq (x + y)
    have hm := hq (x - y)
    have hxp : ⟪f x, x⟫ = 0 := hq x
    have hyp : ⟪f y, y⟫ = 0 := hq y
    simp only [map_add, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right] at hp hm
    linarith
  intro i j
  have h := hbilin (basis3 i) (basis3 j)
  rwa [inner_basis3_right, inner_basis3_right] at h

lemma linMat_orth_of_quad_eq (f : E →ₗ[ℝ] E)
    (hq : ∀ y, ⟪f y, f y⟫ = ⟪y, y⟫) :
    linMat f * (linMat f)ᵀ = 1 := by
  have hbilin : ∀ x y, ⟪f x, f y⟫ = ⟪x, y⟫ := by
    intro x y
    have hp := hq (x + y)
    have hm := hq (x - y)
    have hx := hq x
    have hy := hq y
    simp only [map_add, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right] at hp hm
    rw [real_inner_comm (f x) (f y)] at hp hm
    rw [real_inner_comm x y] at hp hm
    linarith
  ext i j
  have heq := hbilin (basis3 i) (basis3 j)
  rw [inner_basis3_basis3] at heq
  have hl : ⟪f (basis3 i), f (basis3 j)⟫ = (linMat f * (linMat f)ᵀ) i j := by
    rw [innerCoordinates3]
    simp only [linMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  rw [← hl, heq]

lemma linMat_quad_relation (f₁ f₃ : E →ₗ[ℝ] E) (η : ℝ)
    (hq : ∀ y, η * ⟪f₁ y, f₁ y⟫ + (1 - η) * ⟪f₃ y, f₃ y⟫ = ⟪y, y⟫) :
    η • (linMat f₁ * (linMat f₁)ᵀ) + (1 - η) • (linMat f₃ * (linMat f₃)ᵀ) = 1 := by
  have hbilin : ∀ x y,
      η * ⟪f₁ x, f₁ y⟫ + (1 - η) * ⟪f₃ x, f₃ y⟫ = ⟪x, y⟫ := by
    intro x y
    have hp := hq (x + y)
    have hm := hq (x - y)
    have hx := hq x
    have hy := hq y
    simp only [map_add, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right] at hp hm hx hy
    rw [real_inner_comm (f₁ x) (f₁ y)] at hp hm
    rw [real_inner_comm (f₃ x) (f₃ y)] at hp hm
    rw [real_inner_comm x y] at hp hm
    linarith
  ext i j
  have heq := hbilin (basis3 i) (basis3 j)
  rw [inner_basis3_basis3] at heq
  have hl₁ : ⟪f₁ (basis3 i), f₁ (basis3 j)⟫ =
      (linMat f₁ * (linMat f₁)ᵀ) i j := by
    rw [innerCoordinates3]
    simp only [linMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  have hl₃ : ⟪f₃ (basis3 i), f₃ (basis3 j)⟫ =
      (linMat f₃ * (linMat f₃)ᵀ) i j := by
    rw [innerCoordinates3]
    simp only [linMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [← hl₁, ← hl₃, heq]

/-! ### Abstract three-column rank bounds -/

/-- Assemble three linear maps into a single map to `Fin 3 → E`. -/
def colMap {U : Type*} [AddCommGroup U] [Module ℝ U]
    (l : Fin 3 → U →ₗ[ℝ] E) : U →ₗ[ℝ] (Fin 3 → E) where
  toFun u i := l i u
  map_add' u v := by funext i; exact (l i).map_add u v
  map_smul' c u := by funext i; exact (l i).map_smul c u

@[simp] lemma colMap_apply {U : Type*} [AddCommGroup U] [Module ℝ U]
    (l : Fin 3 → U →ₗ[ℝ] E) (u : U) (i : Fin 3) : colMap l u i = l i u := rfl

lemma colMap_ker {U : Type*} [AddCommGroup U] [Module ℝ U]
    (l : Fin 3 → U →ₗ[ℝ] E) (u : U) :
    u ∈ (colMap l).ker ↔ ∀ i, l i u = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

/-- If the middle column is a strictly convex combination in squared norm of
the two outer columns (all pointwise orthogonal), then the middle column is
not surjective and the full three-column map has rank at most two. -/
lemma distinct_rank_le_two {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (l : Fin 3 → U →ₗ[ℝ] E) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (horth : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l i u, l j u⟫ = 0)
    (hrel : ∀ u, ⟪l 1 u, l 1 u⟫ =
      η * ⟪l 0 u, l 0 u⟫ + (1 - η) * ⟪l 2 u, l 2 u⟫) :
    Module.finrank ℝ (colMap l).range ≤ 2 := by
  have hker01 : ∀ u, l 1 u = 0 → l 0 u = 0 := by
    intro u hu
    have h := hrel u
    rw [hu, inner_zero_left] at h
    have h0 : 0 ≤ ⟪l 0 u, l 0 u⟫ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪l 2 u, l 2 u⟫ := real_inner_self_nonneg
    have hz0 : ⟪l 0 u, l 0 u⟫ = 0 := by nlinarith
    exact inner_self_eq_zero.mp hz0
  have hker21 : ∀ u, l 1 u = 0 → l 2 u = 0 := by
    intro u hu
    have h := hrel u
    rw [hu, inner_zero_left] at h
    have h0 : 0 ≤ ⟪l 0 u, l 0 u⟫ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪l 2 u, l 2 u⟫ := real_inner_self_nonneg
    have hz2 : ⟪l 2 u, l 2 u⟫ = 0 := by nlinarith
    exact inner_self_eq_zero.mp hz2
  have hker : (colMap l).ker = (l 1).ker := by
    apply le_antisymm
    · intro u hu
      rw [colMap_ker] at hu
      rw [LinearMap.mem_ker]
      exact hu 1
    · intro u hu
      rw [LinearMap.mem_ker] at hu
      rw [colMap_ker]
      intro i
      fin_cases i
      · exact hker01 u hu
      · exact hu
      · exact hker21 u hu
  have hrank := LinearMap.finrank_range_add_finrank_ker (colMap l)
  have hrank1 := LinearMap.finrank_range_add_finrank_ker (l 1)
  have hdom : Module.finrank ℝ (colMap l).range = Module.finrank ℝ (l 1).range := by
    rw [hker] at hrank
    omega
  rw [hdom]
  by_contra hle
  push_neg at hle
  have hle3 : Module.finrank ℝ (l 1).range ≤ 3 := by
    have h1 := Submodule.finrank_le (l 1).range
    simpa [finrank_euclideanSpace_fin] using h1
  have htop1 : (l 1).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_euclideanSpace_fin]
    omega
  have hsurj : Function.Surjective (l 1) := LinearMap.range_eq_top.mp htop1
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (l 1)
    (LinearMap.range_eq_top.mpr hsurj)
  have hRy : ∀ y : E, l 1 (R y) = y := fun y => LinearMap.congr_fun hR y
  let h0 : E →ₗ[ℝ] E := (l 0).comp R
  let h2 : E →ₗ[ℝ] E := (l 2).comp R
  have h0q : ∀ y : E, ⟪h0 y, y⟫ = 0 := by
    intro y
    have h := horth 0 1 (by decide) (R y)
    simpa [h0, hRy y] using h
  have h2q : ∀ y : E, ⟪h2 y, y⟫ = 0 := by
    intro y
    have h := horth 1 2 (by decide) (R y)
    rw [real_inner_comm] at h
    simpa [h2, hRy y] using h
  have hrelh : ∀ y : E, η * ⟪h0 y, h0 y⟫ + (1 - η) * ⟪h2 y, h2 y⟫ = ⟪y, y⟫ := by
    intro y
    have h := hrel (R y)
    rw [hRy y] at h
    show η * ⟪l 0 (R y), l 0 (R y)⟫ + (1 - η) * ⟪l 2 (R y), l 2 (R y)⟫ = ⟪y, y⟫
    linarith
  have hmat := linMat_quad_relation h0 h2 η hrelh
  exact mat_skew_quad_identity (linMat h0) (linMat h2)
    (linMat_skew_of_quad_zero h0 h0q) (linMat_skew_of_quad_zero h2 h2q) η hmat

/-- A pair of columns with equal pointwise norms has a common kernel. -/
lemma ker_eq_of_quad_eq {U : Type*} [AddCommGroup U] [Module ℝ U]
    (l0 l1 : U →ₗ[ℝ] E) (h : ∀ u, ⟪l0 u, l0 u⟫ = ⟪l1 u, l1 u⟫) :
    l0.ker = l1.ker := by
  apply le_antisymm
  · intro u hu
    rw [LinearMap.mem_ker] at hu
    rw [LinearMap.mem_ker]
    have hh := h u
    rw [hu, inner_zero_left] at hh
    exact inner_self_eq_zero.mp hh.symm
  · intro u hu
    rw [LinearMap.mem_ker] at hu
    rw [LinearMap.mem_ker]
    have hh := h u
    rw [hu, inner_zero_left] at hh
    exact inner_self_eq_zero.mp hh

/-- Repeated-eigenvalue rank bound for three columns: equal pointwise norms of
the first two columns force the full three-column map to have rank at most 3. -/
lemma repeated_rank_le_three {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (l : Fin 3 → U →ₗ[ℝ] E)
    (horth : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l i u, l j u⟫ = 0)
    (heq : ∀ u, ⟪l 0 u, l 0 u⟫ = ⟪l 1 u, l 1 u⟫) :
    Module.finrank ℝ (colMap l).range ≤ 3 := by
  let K : Submodule ℝ U := (l 0).ker
  have hK1 : K = (l 1).ker := ker_eq_of_quad_eq (l 0) (l 1) heq
  have hker01 : ∀ u, l 0 u = 0 ↔ l 1 u = 0 := by
    intro u
    have := congrArg (fun S : Submodule ℝ U => u ∈ S) hK1
    simpa [K, LinearMap.mem_ker] using this
  have hρeq : Module.finrank ℝ (l 0).range = Module.finrank ℝ (l 1).range := by
    have h0 := LinearMap.finrank_range_add_finrank_ker (l 0)
    have h1 := LinearMap.finrank_range_add_finrank_ker (l 1)
    have hk : Module.finrank ℝ (l 0).ker = Module.finrank ℝ (l 1).ker := by rw [← hK1]
    omega
  have hρle : Module.finrank ℝ (l 0).range ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have hle3 : Module.finrank ℝ (l 0).range ≤ 3 := by
      have h1 := Submodule.finrank_le (l 0).range
      simpa [finrank_euclideanSpace_fin] using h1
    have htop : (l 0).range = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_euclideanSpace_fin]
      omega
    have hsurj : Function.Surjective (l 0) := LinearMap.range_eq_top.mp htop
    obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (l 0)
      (LinearMap.range_eq_top.mpr hsurj)
    have hRy : ∀ y : E, l 0 (R y) = y := fun y => LinearMap.congr_fun hR y
    let Q : E →ₗ[ℝ] E := (l 1).comp R
    have hQq : ∀ y : E, ⟪Q y, y⟫ = 0 := by
      intro y
      have h := horth 0 1 (by decide) (R y)
      have h' : ⟪l 1 (R y), l 0 (R y)⟫ = 0 := by
        rw [real_inner_comm]
        exact h
      simpa [Q, hRy y] using h'
    have hskewM : (linMat Q)ᵀ = -linMat Q := by
      ext i j
      have h := linMat_skew_of_quad_zero Q hQq i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, linMat] at h ⊢
      linarith
    have hQn : ∀ y : E, ⟪Q y, Q y⟫ = ⟪y, y⟫ := by
      intro y
      have h := heq (R y)
      simpa [Q, hRy y] using h.symm
    exact mat_orth_skew_impossible (linMat Q) hskewM (linMat_orth_of_quad_eq Q hQn)
  let U12 : Submodule ℝ E := (l 0).range ⊔ (l 1).range
  have horth02 : ∀ w u : U, u ∈ K → ⟪l 0 w, l 2 u⟫ = 0 := by
    intro w u hu
    have hu0 : l 0 u = 0 := LinearMap.mem_ker.mp hu
    have hp := horth 0 2 (by decide) (u + w)
    have hm := horth 0 2 (by decide) (u - w)
    simp only [map_add, map_sub, hu0, zero_add, zero_sub, inner_add_right,
      inner_sub_right, inner_neg_left, inner_neg_right] at hp hm
    linarith
  have horth12 : ∀ w u : U, u ∈ K → ⟪l 1 w, l 2 u⟫ = 0 := by
    intro w u hu
    have hu0 : l 0 u = 0 := LinearMap.mem_ker.mp hu
    have hu1 : l 1 u = 0 := (hker01 u).mp hu0
    have hp := horth 1 2 (by decide) (u + w)
    have hm := horth 1 2 (by decide) (u - w)
    simp only [map_add, map_sub, hu1, zero_add, zero_sub, inner_add_right,
      inner_sub_right, inner_neg_left, inner_neg_right] at hp hm
    linarith
  let l2K : K →ₗ[ℝ] E := (l 2).comp K.subtype
  have hR2orth : l2K.range ≤ U12ᗮ := by
    rintro y ⟨u, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨v0, hv0, v1, hv1, hvsum⟩ := Submodule.mem_sup.mp hv
    subst hvsum
    obtain ⟨w0, rfl⟩ := hv0
    obtain ⟨w1, rfl⟩ := hv1
    simp only [l2K, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [inner_add_left, horth02 w0 u u.property, horth12 w1 u u.property, add_zero]
  -- dimension formula
  have hkerCol : (colMap l).ker = K ⊓ (l 2).ker := by
    ext u
    rw [colMap_ker]
    constructor
    · intro h
      exact ⟨LinearMap.mem_ker.mpr (h 0), LinearMap.mem_ker.mpr (h 2)⟩
    · rintro ⟨h0, h2⟩ i
      fin_cases i
      · exact LinearMap.mem_ker.mp h0
      · exact (hker01 u).mp (LinearMap.mem_ker.mp h0)
      · exact LinearMap.mem_ker.mp h2
  let f : (colMap l).ker →ₗ[ℝ] l2K.ker :=
    { toFun := fun u => ⟨⟨u.val, by
        have hu := (colMap_ker l u.val).mp (LinearMap.mem_ker.mp u.property)
        exact LinearMap.mem_ker.mpr (hu 0)⟩, by
        have hu := (colMap_ker l u.val).mp (LinearMap.mem_ker.mp u.property)
        exact LinearMap.mem_ker.mpr (hu 2)⟩
      map_add' := by intro a b; apply Subtype.ext; apply Subtype.ext; rfl
      map_smul' := by intro c a; apply Subtype.ext; apply Subtype.ext; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact congrArg (fun z : l2K.ker => ((z : K) : U)) hab
    · intro v
      obtain ⟨u, hu⟩ := v
      have huK : u.val ∈ K := u.property
      have hu2 : l 2 u.val = 0 := by
        have := LinearMap.mem_ker.mp hu
        simpa [l2K] using this
      have hucol : u.val ∈ (colMap l).ker := by
        rw [colMap_ker]
        intro i
        fin_cases i
        · exact LinearMap.mem_ker.mp huK
        · exact (hker01 u.val).mp (LinearMap.mem_ker.mp huK)
        · exact hu2
      refine ⟨⟨u.val, hucol⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      rfl
  have hkerdim : Module.finrank ℝ (colMap l).ker = Module.finrank ℝ l2K.ker :=
    (LinearEquiv.ofBijective f hf).finrank_eq
  have hformula : Module.finrank ℝ (colMap l).range =
      Module.finrank ℝ (l 0).range + Module.finrank ℝ l2K.range := by
    have hc := LinearMap.finrank_range_add_finrank_ker (colMap l)
    have h0 := LinearMap.finrank_range_add_finrank_ker (l 0)
    have h2 : Module.finrank ℝ l2K.range + Module.finrank ℝ (colMap l).ker =
        Module.finrank ℝ (l 0).ker := by
      have h := LinearMap.finrank_range_add_finrank_ker l2K
      rw [← hkerdim] at h
      simpa [K] using h
    change Module.finrank ℝ (colMap l).range + Module.finrank ℝ (colMap l).ker =
      Module.finrank ℝ U at hc
    change Module.finrank ℝ (l 0).range + Module.finrank ℝ (l 0).ker =
      Module.finrank ℝ U at h0
    omega
  by_cases hρ0 : Module.finrank ℝ (l 0).range = 0
  · have hρ1eq0 : Module.finrank ℝ (l 1).range = 0 := by rw [← hρeq]; exact hρ0
    have hl0z : l 0 = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hρ0)
    have hl1z : l 1 = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hρ1eq0)
    have hkercol : (colMap l).ker = (l 2).ker := by
      ext u
      rw [colMap_ker]
      constructor
      · intro h; exact h 2
      · intro h i
        fin_cases i
        · simpa using congrFun (congrArg DFunLike.coe hl0z) u
        · simpa using congrFun (congrArg DFunLike.coe hl1z) u
        · exact h
    have hc := LinearMap.finrank_range_add_finrank_ker (colMap l)
    have h2 := LinearMap.finrank_range_add_finrank_ker (l 2)
    rw [hkercol] at hc
    have hle : Module.finrank ℝ (l 2).range ≤ 3 := by
      have := Submodule.finrank_le (l 2).range
      simpa [finrank_euclideanSpace_fin] using this
    omega
  · have hρpos : 0 < Module.finrank ℝ (l 0).range := Nat.pos_of_ne_zero hρ0
    have hU12dim : 2 ≤ Module.finrank ℝ U12 := by
      by_contra hlt
      push_neg at hlt
      have hle_fr : Module.finrank ℝ (l 0).range ≤ Module.finrank ℝ U12 :=
        Submodule.finrank_mono le_sup_left
      have hr0eq1 : Module.finrank ℝ (l 0).range = 1 := by omega
      have hU12eq1 : Module.finrank ℝ U12 = 1 := by omega
      have hU12eq : U12 = (l 0).range :=
        (Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)).symm
      obtain ⟨v, hvne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hρpos
      obtain ⟨w, hw⟩ := v.property
      have hwne : l 0 w ≠ 0 := by
        intro h0
        have hv0 : (v : E) = 0 := by rw [← hw, h0]
        exact hvne (Subtype.ext hv0)
      have hspan : (l 0).range = Submodule.span ℝ {l 0 w} := by
        symm
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst x
          exact ⟨w, rfl⟩
        · rw [finrank_span_singleton (K := ℝ) (V := E) (v := l 0 w) hwne]
          exact hr0eq1.symm
      have hl1mem : l 1 w ∈ (l 0).range := by
        have hmem : l 1 w ∈ U12 :=
          Submodule.mem_sup_right (S := (l 0).range) (T := (l 1).range) (x := l 1 w)
            ⟨w, rfl⟩
        rwa [hU12eq] at hmem
      rw [hspan] at hl1mem
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hl1mem
      have hinner := horth 0 1 (by decide) w
      rw [← ha, real_inner_smul_right] at hinner
      have hnorm : ⟪l 0 w, l 0 w⟫ ≠ 0 := by
        intro hzero
        exact hwne (inner_self_eq_zero.mp hzero)
      have ha0 : a = 0 := (mul_eq_zero.mp hinner).resolve_right hnorm
      have hl1w : l 1 w = 0 := by rw [← ha, ha0, zero_smul]
      exact hwne ((hker01 w).mpr hl1w)
    have hR2le1 : Module.finrank ℝ l2K.range ≤ 1 := by
      have horthsum := Submodule.finrank_add_finrank_orthogonal U12 (𝕜 := ℝ)
      rw [finrank_euclideanSpace_fin] at horthsum
      have hle := Submodule.finrank_mono hR2orth
      omega
    omega

end Sphere.Proofs.M864Work
