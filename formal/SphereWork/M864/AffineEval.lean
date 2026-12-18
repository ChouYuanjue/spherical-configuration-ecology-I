import SphereWork.M864.DiagIndep
import SphereWork.M864.MatrixParam
import SphereWork.M864.TangentKernel
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option maxHeartbeats 800000

/-! Diagonal evaluation of affine-lift symmetric `4 × 4` matrices written as
`[[A,b],[bᵀ,0]]`, and the resulting `9 - 7 = 2` dimension bound. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-- Quadratic form of a symmetric `3 × 3` matrix at a vector. -/
def quad3 (A : sym3Sub) (x : E) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, x a * A.val a b * x b

/-- The symmetric matrix `u uᵀ` as an element of `sym3Sub`. -/
def sym3Outer (u : E) : sym3Sub :=
  ⟨fun a b => u a * u b, by
    ext a b
    change u b * u a = u a * u b
    ring⟩

lemma quad3_outer (u x : E) : quad3 (sym3Outer u) x = ⟪x, u⟫ ^ 2 := by
  simp only [quad3, sym3Outer, Fin.sum_univ_three, innerCoordinates3]
  ring

lemma quad3_add (A B : sym3Sub) (x : E) :
    quad3 (A + B) x = quad3 A x + quad3 B x := by
  unfold quad3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [Submodule.coe_add, Matrix.add_apply]
  ring

lemma quad3_smul (c : ℝ) (A : sym3Sub) (x : E) :
    quad3 (c • A) x = c * quad3 A x := by
  unfold quad3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul]
  ring

@[simp] lemma quad3_zero (x : E) : quad3 0 x = 0 := by
  simp [quad3]

/-- The linear map `(A,b) ↦ (x_iᵀ A x_i + 2 b·x_i)_i` of the seven affine-lift
diagonal evaluations. -/
def eval9Lin (X : Points 7) : (sym3Sub × E) →ₗ[ℝ] (Fin 7 → ℝ) where
  toFun p i := quad3 p.1 (X i) + 2 * ⟪p.2, X i⟫
  map_add' p q := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, quad3_add, inner_add_left, Pi.add_apply]
    ring
  map_smul' c p := by
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, quad3_smul, real_inner_smul_left,
      RingHom.id_apply, Pi.smul_apply]
    ring

@[simp] lemma eval9Lin_apply (X : Points 7) (p : sym3Sub × E) (i : Fin 7) :
    eval9Lin X p i = quad3 p.1 (X i) + 2 * ⟪p.2, X i⟫ := rfl

lemma finrank_sym3_prod_E : Module.finrank ℝ (sym3Sub × E) = 9 := by
  rw [Module.finrank_prod, finrank_sym3, finrank_euclideanSpace_fin]

lemma basis3_inner_left (a : Fin 3) (x : E) :
    ⟪basis3 a, x⟫ = x a := by
  rw [innerCoordinates3]
  fin_cases a <;> simp [basis3, xyz] <;> ring

lemma basis3_inner_right (a : Fin 3) (x : E) :
    ⟪x, basis3 a⟫ = x a := by
  rw [real_inner_comm]
  exact basis3_inner_left a x

/-- The seven affine-lift evaluations are linearly independent, hence the dual
map of `eval9Lin` is injective. -/
lemma eval9_dualMap_injective (hM855 : M855) {X : Points 7} (hsmall : smallSeven X) :
    Function.Injective (eval9Lin X).dualMap := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  let c : Fin 7 → ℝ := fun i => φ (fun j => if i = j then 1 else 0)
  have hφ_apply (v : Fin 7 → ℝ) : φ v = ∑ i, v i * c i := by
    have h := LinearMap.pi_apply_eq_sum_univ φ v
    simpa [c, smul_eq_mul, mul_comm] using h
  have hzero (p : sym3Sub × E) :
      ∑ i, (quad3 p.1 (X i) + 2 * ⟪p.2, X i⟫) * c i = 0 := by
    have h := congrArg (fun ψ : Module.Dual ℝ (sym3Sub × E) => ψ p) hφ
    have h' : φ (eval9Lin X p) = 0 := by simpa using h
    rw [hφ_apply] at h'
    simpa [mul_comm] using h'
  have hvec_coord (a : Fin 3) : ∑ i, X i a * c i = 0 := by
    have h := hzero (0, basis3 a)
    have h2 : (2 : ℝ) * ∑ i, X i a * c i = 0 := by
      rw [← h]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [eval9Lin_apply, quad3_zero, zero_add]
      rw [basis3_inner_left]
      ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hvec : (∑ i, c i • X i) = 0 := by
    apply PiLp.ext
    intro a
    have ha := hvec_coord a
    calc
      (∑ i, c i • X i) a = ∑ i, (c i • X i) a := by simp [Finset.sum_apply]
      _ = ∑ i, X i a * c i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp [PiLp.smul_apply, smul_eq_mul, mul_comm]
      _ = 0 := ha
  have hquad (u : E) : ∑ i, (⟪X i, u⟫) ^ 2 * c i = 0 := by
    have h := hzero (sym3Outer u, 0)
    simpa [quad3_outer, inner_zero_left, mul_zero, add_zero] using h
  have hpol (u v : E) : ∑ i, (⟪X i, u⟫ * ⟪X i, v⟫) * c i = 0 := by
    have h1 := hquad (u + v)
    have h2 := hquad u
    have h3 := hquad v
    have hcomb : (∑ i, (⟪X i, u + v⟫) ^ 2 * c i)
        = (∑ i, (⟪X i, u⟫) ^ 2 * c i) + (∑ i, (⟪X i, v⟫) ^ 2 * c i)
          + 2 * ∑ i, (⟪X i, u⟫ * ⟪X i, v⟫) * c i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_add_right]
      ring
    rw [h1, h2, h3] at hcomb
    nlinarith
  have houter : ∀ a b : Fin 3, ∑ i, c i * (X i a * X i b) = 0 := by
    intro a b
    have h := hpol (basis3 a) (basis3 b)
    simp only [basis3_inner_right] at h
    have h' : ∑ i, (X i a * X i b) * c i = 0 := h
    rw [← h']
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hci : ∀ i, c i = 0 := outer_diag_independent hM855 hsmall c houter hvec
  apply LinearMap.ext
  intro v
  rw [hφ_apply v, LinearMap.zero_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [hci i, mul_zero]

lemma finrank_ker_eval9Lin (hM855 : M855) {X : Points 7} (hsmall : smallSeven X) :
    Module.finrank ℝ (eval9Lin X).ker = 2 := by
  have hinj := eval9_dualMap_injective hM855 hsmall
  have hsurj : Function.Surjective (eval9Lin X) :=
    (LinearMap.dualMap_injective_iff).mp hinj
  have hrank := LinearMap.finrank_range_add_finrank_ker (eval9Lin X)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
  have hdom := finrank_sym3_prod_E
  have hcod : Module.finrank ℝ (Fin 7 → ℝ) = 7 := by simp
  rw [hdom, hcod] at hrank
  omega

end Sphere.Proofs.M864Work
