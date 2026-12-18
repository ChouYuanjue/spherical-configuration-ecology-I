import SphereTasks.Part1B
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Module

namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n : ℕ}

/-! Intrinsic normal-space decomposition by the rotation Gram form. This
uses the normal-slice idea in M130 but does not choose three coordinate axes. -/
def skewSpace : Submodule ℝ (E →L[ℝ] E) where
  carrier := {A | ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB x y
    change ⟪A x+B x,y⟫ + ⟪x,A y+B y⟫ = 0
    rw [inner_add_left,inner_add_right]
    calc
      _ = (⟪A x,y⟫ + ⟪x,A y⟫) + (⟪B x,y⟫ + ⟪x,B y⟫) := by abel
      _ = 0 := by rw [hA x y,hB x y,add_zero]
  smul_mem' := by
    intro c A hA x y
    change ⟪c • A x,y⟫ + ⟪x,c • A y⟫ = 0
    rw [real_inner_smul_left,real_inner_smul_right,← mul_add,hA x y,mul_zero]

def evalSkew (X : Points n) : skewSpace →ₗ[ℝ] Points n where
  toFun A i := A.val (X i)
  map_add' A B := by rfl
  map_smul' c A := by rfl

theorem evalSkew_injective {X : Points n} (hX : FullRank X) :
    Function.Injective (evalSkew X) := by
  intro A B h
  apply Subtype.ext
  have h₁ : A.val.toLinearMap = B.val.toLinearMap :=
    LinearMap.ext_on_range hX (fun i => congrFun h i)
  ext x : 1
  exact DFunLike.congr_fun h₁ x

theorem evalSkew_image {X v : Points n} :
    (∃ A, evalSkew X A = v) ↔ Rotational X v := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨A.val.toLinearMap,A.property,fun _ => rfl⟩
  · rintro ⟨A,hA,hv⟩
    refine ⟨⟨A.toContinuousLinearMap,hA⟩,?_⟩
    funext i
    exact (hv i).symm

def radial (X : Points n) : Points n →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ⟪X i,v i⟫
  map_add' v w := by ext i; simp [inner_add_right]
  map_smul' a v := by ext i; simp [real_inner_smul_right]

def tangentSpace (X : Points n) : Submodule ℝ (Points n) := (radial X).ker

theorem mem_tangentSpace {X v : Points n} :
    v ∈ tangentSpace X ↔ Tangent X v := LinearMap.mem_ker.trans funext_iff

theorem evalSkew_tangent (X : Points n) (A : skewSpace) :
    evalSkew X A ∈ tangentSpace X := by
  apply mem_tangentSpace.mpr
  intro i
  have hi := A.property (X i) (X i)
  change ⟪X i,A.val (X i)⟫ = 0
  rw [real_inner_comm (X i) (A.val (X i))] at hi
  linarith

def moment (X : Points n) : Points n →ₗ[ℝ] Module.Dual ℝ skewSpace where
  toFun v :=
    { toFun := fun A => ∑ i, ⟪v i,evalSkew X A i⟫
      map_add' A B := by simp [Pi.add_apply,inner_add_right,Finset.sum_add_distrib]
      map_smul' c A := by simp [Pi.smul_apply,real_inner_smul_right,Finset.mul_sum] }
  map_add' v w := by
    ext A
    simp [Pi.add_apply,inner_add_left,Finset.sum_add_distrib]
  map_smul' c v := by
    ext A
    simp [Pi.smul_apply,real_inner_smul_left,Finset.mul_sum]

def normalSpace (X : Points n) : Submodule ℝ (Points n) :=
  tangentSpace X ⊓ (moment X).ker

theorem mem_normalSpace {X v : Points n} :
    v ∈ normalSpace X ↔ normalSlice X v := by
  change (v ∈ tangentSpace X ∧ v ∈ (moment X).ker) ↔ _
  refine and_congr mem_tangentSpace ⟨?_,?_⟩
  · intro h u hu
    obtain ⟨A,rfl⟩ := evalSkew_image.mpr hu
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp h) A
  · intro h
    apply LinearMap.mem_ker.mpr
    ext A
    exact h _ (evalSkew_image.mp ⟨A,rfl⟩)

private lemma eq_zero_of_inner_sum {v : Points n} (h : ∑ i, ⟪v i,v i⟫ = 0) : v = 0 := by
  have h' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => real_inner_self_nonneg (x := v i))).mp h
  funext i
  exact inner_self_eq_zero.mp (h' i (Finset.mem_univ i))

theorem normal_not_rotational {X v : Points n}
    (hv : v ∈ normalSpace X) (hn : v ≠ 0) : ¬ Rotational X v := by
  intro hr
  exact hn (eq_zero_of_inner_sum ((mem_normalSpace.mp hv).2 v hr))

def rotMoment (X : Points n) : skewSpace →ₗ[ℝ] Module.Dual ℝ skewSpace :=
  (moment X).comp (evalSkew X)

theorem rotMoment_injective {X : Points n} (hX : FullRank X) :
    Function.Injective (rotMoment X) := by
  intro A B h
  have h0 : rotMoment X (A-B) = 0 :=
    ((rotMoment X).map_sub A B).trans (sub_eq_zero.mpr h)
  have hEv : evalSkew X (A-B) = 0 :=
    eq_zero_of_inner_sum (DFunLike.congr_fun h0 (A-B))
  have hab : A-B = 0 := evalSkew_injective hX (hEv.trans ((evalSkew X).map_zero).symm)
  exact sub_eq_zero.mp hab

private theorem injectiveToDual_surjective {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (h : Function.Injective A) : Function.Surjective A :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Subspace.dual_finrank_eq (K:=ℝ) (V:=V)).symm) (f:=A)).mp h

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem rotMoment_surjective {X : Points n} (hX : FullRank X) :
    Function.Surjective (rotMoment X) := by
  letI : FiniteDimensional ℝ ↥skewSpace :=
    FiniteDimensional.of_injective (evalSkew X) (evalSkew_injective hX)
  exact injectiveToDual_surjective (V:=↥skewSpace) (A:=rotMoment X) (rotMoment_injective hX)

def joinTangent (X : Points n) : (skewSpace × normalSpace X) →ₗ[ℝ] tangentSpace X where
  toFun p := ⟨evalSkew X p.1 + p.2.val,(tangentSpace X).add_mem
    (evalSkew_tangent X p.1) p.2.property.1⟩
  map_add' p q := by
    apply Subtype.ext
    change evalSkew X (p.1+q.1) + (p.2.val+q.2.val) =
      (evalSkew X p.1+p.2.val) + (evalSkew X q.1+q.2.val)
    rw [map_add]
    abel
  map_smul' c p := by
    apply Subtype.ext
    change evalSkew X (c • p.1) + c • p.2.val = c • (evalSkew X p.1 + p.2.val)
    rw [map_smul,smul_add]

theorem joinTangent_bijective {X : Points n} (hX : FullRank X) :
    Function.Bijective (joinTangent X) := by
  constructor
  · intro p q h
    have he : evalSkew X p.1 + p.2.val = evalSkew X q.1 + q.2.val := congrArg Subtype.val h
    have hmp : moment X p.2.val = 0 := LinearMap.mem_ker.mp p.2.property.2
    have hmq : moment X q.2.val = 0 := LinearMap.mem_ker.mp q.2.property.2
    have hm := congrArg (moment X) he
    rw [map_add,map_add,hmp,hmq,add_zero,add_zero] at hm
    have h₁ : p.1 = q.1 := rotMoment_injective hX hm
    refine Prod.ext h₁ (Subtype.ext ?_)
    rw [h₁] at he
    exact add_left_cancel he
  · intro v
    obtain ⟨A,hA⟩ := rotMoment_surjective hX (moment X v.val)
    let u := v.val - evalSkew X A
    have hu : u ∈ normalSpace X := by
      constructor
      · exact (tangentSpace X).sub_mem v.property (evalSkew_tangent X A)
      · apply LinearMap.mem_ker.mpr
        change moment X (v.val - evalSkew X A) = 0
        rw [map_sub,← hA]
        exact sub_self _
    refine ⟨(A,⟨u,hu⟩),Subtype.ext ?_⟩
    change evalSkew X A + (v.val-evalSkew X A) = v.val
    abel

def finiteContEquiv {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ₗ[ℝ] W) (h : Function.Bijective f) : V ≃L[ℝ] W :=
  (LinearEquiv.ofBijective f h).toContinuousLinearEquiv

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
def tangentIso {X : Points n} (hX : FullRank X) :
    (skewSpace × normalSpace X) ≃L[ℝ] tangentSpace X := by
  letI : FiniteDimensional ℝ ↥skewSpace :=
    FiniteDimensional.of_injective (evalSkew X) (evalSkew_injective hX)
  exact finiteContEquiv (V:=↥skewSpace × ↥(normalSpace X)) (W:=↥(tangentSpace X))
    (joinTangent X) (joinTangent_bijective hX)

end Sphere.Proofs.M504Work
