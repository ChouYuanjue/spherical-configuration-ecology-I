import SphereWork.M864.MotionBlock
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Linear setup for M864: linear velocity sections and the compression maps
on the zero-mass kernel slice. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-- A linear section of admissible velocities inside the common tangent space. -/
noncomputable def velJ (X : Points 7) : blockIntersection X →ₗ[ℝ] Points 7 :=
  (velocity_lift X).choose

lemma velJ_allowed (X : Points 7) (a : blockIntersection X) :
    allowedVelocity X (velJ X a) :=
  ((velocity_lift X).choose_spec a).1

lemma velJ_edgeVelocity (X : Points 7) (a : blockIntersection X) :
    edgeVelocity X (velJ X a) = a.val :=
  ((velocity_lift X).choose_spec a).2

/-- Precomposition of a linear map on `Vec 7` with a submodule subtype. -/
def precompSubtype {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) : (V →ₗ[ℝ] E) →ₗ[ℝ] (S →ₗ[ℝ] E) where
  toFun A := A.comp S.subtype
  map_add' A B := by apply LinearMap.ext; intro x; rfl
  map_smul' c A := by apply LinearMap.ext; intro x; rfl

/-- The full off-diagonal map `K → E` attached to an edge velocity. -/
def BfullLin (X : Points 7) : blockIntersection X →ₗ[ℝ] (kernelSpace X →ₗ[ℝ] E) :=
  (precompSubtype (kernelSpace X)).comp ((pointMapLinear).comp (velJ X))

/-- Restriction of `Bfull` to the zero-mass hyperplane `K₀`. -/
def PhiLin (X : Points 7) : blockIntersection X →ₗ[ℝ] (kernelZeroSum X →ₗ[ℝ] E) :=
  (precompSubtype (kernelZeroSum X)).comp ((pointMapLinear).comp (velJ X))

def Bfull (X : Points 7) (a : blockIntersection X) : kernelSpace X →ₗ[ℝ] E :=
  BfullLin X a

def Phi (X : Points 7) (a : blockIntersection X) : kernelZeroSum X →ₗ[ℝ] E :=
  PhiLin X a

@[simp] lemma Bfull_apply (X : Points 7) (a : blockIntersection X)
    (z : kernelSpace X) : Bfull X a z = vertexMap (velJ X a) z.val := by
  rfl

@[simp] lemma Phi_apply (X : Points 7) (a : blockIntersection X)
    (z : kernelZeroSum X) : Phi X a z = vertexMap (velJ X a) z.val := by
  rfl

lemma Bfull_add (X : Points 7) (a b : blockIntersection X) :
    Bfull X (a+b) = Bfull X a + Bfull X b :=
  (BfullLin X).map_add a b

lemma Bfull_smul (X : Points 7) (c : ℝ) (a : blockIntersection X) :
    Bfull X (c • a) = c • Bfull X a :=
  (BfullLin X).map_smul c a

lemma Phi_add (X : Points 7) (a b : blockIntersection X) :
    Phi X (a+b) = Phi X a + Phi X b :=
  (PhiLin X).map_add a b

lemma Phi_smul (X : Points 7) (c : ℝ) (a : blockIntersection X) :
    Phi X (c • a) = c • Phi X a :=
  (PhiLin X).map_smul c a

/-- The edge matrix of an allowed velocity acts through the point map as `X ∘ B`. -/
lemma edgeAction_eq_X_Bfull (X : Points 7) (a : blockIntersection X)
    (z : kernelSpace X) (i : Fin 7) :
    edgeAction a.val z.val i = ⟪X i, Bfull X a z⟫ := by
  have hv : allowedVelocity X (velJ X a) := velJ_allowed X a
  have he : edgeVelocity X (velJ X a) = a.val := velJ_edgeVelocity X a
  rw [← he, edgeAction_velocity X (velJ X a) hv.1]
  have hz : vertexMap X z.val = 0 := z.property
  rw [hz, inner_zero_right, add_zero]
  rfl

lemma edgeMatrix_vec_eq_Bfull (X : Points 7) (a : blockIntersection X)
    (z : kernelSpace X) :
    (fun i => ∑ j, edgeMatrix a.val i j * z.val j) = fun i => ⟪X i, Bfull X a z⟫ := by
  funext i
  rw [← edgeAction_eq_X_Bfull X a z i]
  rfl

/-- If `Phi a = 0`, then `Bfull a` factors through the mass functional on `K`. -/
lemma Bfull_factor_of_Phi_zero (X : Points 7) {w : Vec 7}
    (hw : w ∈ kernelSpace X) (hsw : coeffSum w ≠ 0)
    (a : blockIntersection X) (hPhi : Phi X a = 0) :
    ∀ z : kernelSpace X, Bfull X a z =
      coeffSum z.val • ((coeffSum w)⁻¹ • Bfull X a ⟨w,hw⟩) := by
  intro z
  let c := coeffSum z.val / coeffSum w
  let z0 : Vec 7 := z.val - c • w
  have hz0K : z0 ∈ kernelSpace X := by
    change vertexMap X (z.val - c • w) = 0
    rw [map_sub, map_smul]
    have hzz : vertexMap X z.val = 0 := z.property
    have hww : vertexMap X w = 0 := hw
    rw [hzz, hww, smul_zero, sub_zero]
  have hz0S : coeffSum z0 = 0 := by
    simp only [z0, map_sub, map_smul]
    change coeffSum z.val - c * coeffSum w = 0
    unfold c
    rw [div_mul_cancel₀ _ hsw, sub_self]
  let z0K : kernelSpace X := ⟨z0, hz0K⟩
  let z0S : kernelZeroSum X := ⟨z0, hz0K, hz0S⟩
  have hphi0 := congrArg (fun f : kernelZeroSum X →ₗ[ℝ] E => f z0S) hPhi
  simp only [Phi_apply, LinearMap.zero_apply] at hphi0
  have hdecomp : Bfull X a z = Bfull X a z0K + c • Bfull X a ⟨w,hw⟩ := by
    have hz_eq : z = z0K + c • (⟨w,hw⟩ : kernelSpace X) := by
      apply Subtype.ext
      simp only [z0K, z0, Submodule.coe_add, Submodule.coe_smul, sub_add_cancel]
    rw [hz_eq, map_add, map_smul]
  have hzero : Bfull X a z0K = 0 := by
    change vertexMap (velJ X a) z0K.val = 0
    exact hphi0
  rw [hdecomp, hzero, zero_add]
  simp only [c]
  rw [div_eq_mul_inv, mul_smul]

end Sphere.Proofs.M864Work
