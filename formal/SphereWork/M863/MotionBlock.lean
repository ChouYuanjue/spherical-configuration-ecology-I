import SphereWork.M863.MatchingZero
import SphereWork.M863.OddDeterminant
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A two-dimensional compression range with the mass-orthogonal velocity
branch gives both a fixed-kernel Gram displacement and a nonzero conformal
three-dimensional velocity block. -/
noncomputable section
namespace Sphere.Proofs.M863Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

abbrev admissibleSpace (X : Points 7) :=
  (radialMap X).ker ⊓ (edgeClasses X).comap (velocityMap X)

def admissibleToEdges (X : Points 7) :
    admissibleSpace X →ₗ[ℝ] blockIntersection X where
  toFun v := ⟨velocityMap X v.val, ⟨by
    rw [gramTangent_eq_map]
    exact Submodule.mem_map.mpr ⟨v.val,v.property.1,rfl⟩, v.property.2⟩⟩
  map_add' x y := Subtype.ext ((velocityMap X).map_add x.val y.val)
  map_smul' a x := Subtype.ext ((velocityMap X).map_smul a x.val)

lemma admissibleToEdges_surjective (X : Points 7) :
    Function.Surjective (admissibleToEdges X) := by
  intro a
  have h : a.val∈gramTangent X := a.property.1
  rw [gramTangent_eq_map] at h
  obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp h
  have hg : velocityMap X v ∈ edgeClasses X := he.symm ▸ a.property.2
  exact ⟨⟨v,hv,hg⟩,Subtype.ext he⟩

lemma velocity_lift (X : Points 7) :
    ∃ J : blockIntersection X →ₗ[ℝ] Points 7,
      ∀ a, allowedVelocity X (J a) ∧ edgeVelocity X (J a)=a.val := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective (admissibleToEdges X)
    (LinearMap.range_eq_top.mpr (admissibleToEdges_surjective X))
  let J := (admissibleSpace X).subtype.comp R
  refine ⟨J,fun a => ?_⟩
  have h : admissibleToEdges X (R a)=a := LinearMap.congr_fun hR a
  exact ⟨⟨(radialMap_ker X (J a)).mp (R a).property.1,(R a).property.2⟩,
    congrArg (fun y : blockIntersection X => (y.val : EdgeSpace 7)) h⟩

def pointMapLinear : Points 7 →ₗ[ℝ] (Vec 7 →ₗ[ℝ] E) where
  toFun := vertexMap
  map_add' x y := LinearMap.ext fun z => vertexMap_add_field x y z
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change vertexMap (c • x) z=c • vertexMap x z
    simp only [vertexMap_apply,Pi.smul_apply,smul_smul,Finset.smul_sum]
    congr 1
    funext i
    rw [mul_comm (z i) c]

def restrictPointMap (X : Points 7) :
    (Vec 7 →ₗ[ℝ] E) →ₗ[ℝ] (kernelZeroSum X →ₗ[ℝ] E) where
  toFun A := A.comp (kernelZeroSum X).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def motionBlock (X : Points 7) (J : blockIntersection X →ₗ[ℝ] Points 7) :
    blockIntersection X →ₗ[ℝ] (kernelZeroSum X →ₗ[ℝ] E) :=
  (restrictPointMap X).comp (pointMapLinear.comp J)

lemma vertexBlock_bijective_of_nonzero (hM862 : M862) {X : Points 7}
    (hsmall : smallSeven X) (hp : persistentAt X)
    (hspan : (twoFormMap X).range=compressedRange X)
    (hdim : Module.finrank ℝ (kernelZeroSum X)=3)
    (v : Points 7) (hv : allowedVelocity X v)
    (hn : (vertexMap v).comp (kernelZeroSum X).subtype ≠ 0) :
    Function.Bijective ((vertexMap v).comp (kernelZeroSum X).subtype) := by
  let F := (vertexMap v).comp (kernelZeroSum X).subtype
  unfold Function.Bijective
  obtain ⟨a,b,hab⟩ := allowed_second_form hM862 hsmall hp hspan v hv
  have h0 (z : kernelZeroSum X) : 2*⟪F z,F z⟫=a*coeffDot z.val z.val := by
    change 2*⟪vertexMap v z.val,vertexMap v z.val⟫=_
    have e := hab z.val z.val z.property.1 z.property.1
    have hz : coeffSum z.val=0 := z.property.2
    rw [hz,mul_zero,mul_zero,add_zero] at e
    exact e
  have ha : a≠0 := by
    intro hz
    apply hn
    apply LinearMap.ext
    intro z
    change F z=0
    have h := h0 z
    rw [hz,zero_mul] at h
    exact inner_self_zero_vec (by linarith only [h])
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    have e := LinearMap.mem_ker.mp hz
    have h := h0 z
    rw [e,inner_zero_left,mul_zero] at h
    exact Subtype.ext (coeffDot_eq_zero ((mul_eq_zero.mp h.symm).resolve_left ha))
  refine ⟨hi,LinearMap.range_eq_top.mp ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hi,hdim,finrank_euclideanSpace_fin]

lemma matrix_det_ne_of_bijective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (bV : Module.Basis (Fin 3) ℝ V) (bW : Module.Basis (Fin 3) ℝ W)
    (F : V →ₗ[ℝ] W) (hF : Function.Bijective F) :
    Matrix.det (LinearMap.toMatrix bV bW F)≠0 := by
  let Q := LinearEquiv.ofBijective F hF
  have hQ : Q.symm.toLinearMap.comp F = LinearMap.id := by
    ext x
    exact Q.symm_apply_apply x
  have hm : LinearMap.toMatrix bW bV Q.symm.toLinearMap * LinearMap.toMatrix bV bW F = 1 := by
    rw [← LinearMap.toMatrix_comp bV bW bV,hQ,LinearMap.toMatrix_id]
  intro hz
  have h := congrArg Matrix.det hm
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at h
  norm_num at h

lemma deformation_velocities (hM862 : M862) (hM857 : M857) {X : Points 7}
    (hsmall : smallSeven X) (hp : persistentAt X)
    (hspan : (twoFormMap X).range=compressedRange X)
    (hK0 : Module.finrank ℝ (kernelZeroSum X)=3)
    {w : Vec 7} (hw : w∈kernelSpace X) (hmw : coeffSum w≠0)
    (hwkill : ∀ v, allowedVelocity X v → vertexMap v w=0)
    (hactive : ∃ v, allowedVelocity X v ∧ ∃ z∈kernelZeroSum X, vertexMap v z≠0) :
    ∃ v0 v1 : Points 7, allowedVelocity X v0 ∧ allowedVelocity X v1 ∧
      edgeVelocity X v0≠0 ∧ (∀ z∈kernelSpace X,vertexMap v0 z=0) ∧
      Function.Bijective ((vertexMap v1).comp (kernelZeroSum X).subtype) := by
  obtain ⟨J,hJ⟩ := velocity_lift X
  let L := motionBlock X J
  let bK : Module.Basis (Fin 3) ℝ (kernelZeroSum X) := (Module.finBasis ℝ (kernelZeroSum X)).reindex (finCongr hK0)
  let bE : Module.Basis (Fin 3) ℝ E := (Module.finBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
  let A : blockIntersection X →ₗ[ℝ] Mat3 := (LinearMap.toMatrix bK bE).toLinearMap.comp L
  have hA (B : Mat3) (hb : B∈A.range) (hn : B≠0) : B.det≠0 := by
    obtain ⟨a,rfl⟩ := LinearMap.mem_range.mp hb
    change Matrix.det (LinearMap.toMatrix bK bE (L a))≠0
    have hLa : L a≠0 := by
      intro e
      apply hn
      change LinearMap.toMatrix bK bE (L a)=0
      rw [e,map_zero]
    exact matrix_det_ne_of_bijective bK bE (L a)
      (vertexBlock_bijective_of_nonzero hM862 hsmall hp hspan hK0 (J a) (hJ a).1 hLa)
  have hsmallDim := invertible_subspace_dim_le_one A.range hA
  have hlargeDim : 2≤Module.finrank ℝ (blockIntersection X) := by
    have hh := hM857 X hsmall hp
    change 2 ≤ tangentRank7 X
    rcases (repeatedEdges X).eq_empty_or_nonempty with he|he
    · rw [hh.2.2.1 he]
      decide
    · exact (hh.2.2.2 he).1
  have hK := LinearMap.finrank_range_add_finrank_ker A
  have hKpos : 0 < Module.finrank ℝ A.ker := by omega
  have ha0 : ∃ a : blockIntersection X, a∈A.ker ∧ a≠0 := by
    by_contra! h
    have hbot : A.ker=⊥ := (Submodule.eq_bot_iff _).mpr (fun a ha => h a ha)
    rw [hbot,finrank_bot] at hKpos
    contradiction
  obtain ⟨a0,ha0,ha0nz⟩ := ha0
  have hL0 : L a0=0 := by
    apply (LinearMap.toMatrix bK bE).injective
    rw [map_zero]
    exact LinearMap.mem_ker.mp ha0
  have hkill (z : Vec 7) (hz : z∈kernelSpace X) : vertexMap (J a0) z=0 := by
    let k := z - (coeffSum z/coeffSum w) • w
    have hKz : k∈kernelSpace X :=
      (kernelSpace X).sub_mem hz ((kernelSpace X).smul_mem _ hw)
    have hSz : coeffSum k=0 := by
      dsimp only [k]
      rw [map_sub,map_smul]
      change coeffSum z - (coeffSum z/coeffSum w)*coeffSum w=0
      rw [div_mul_cancel₀ _ hmw,sub_self]
    have hzk : vertexMap (J a0) k=0 :=
      LinearMap.congr_fun hL0 ⟨k,⟨hKz,hSz⟩⟩
    have hw0 := hwkill (J a0) (hJ a0).1
    change vertexMap (J a0) (z-(coeffSum z/coeffSum w) • w)=0 at hzk
    rwa [map_sub,map_smul,hw0,smul_zero,sub_zero] at hzk
  obtain ⟨v1,hv1,z,hz,hzv⟩ := hactive
  have hL1 : (vertexMap v1).comp (kernelZeroSum X).subtype≠0 := by
    intro h
    exact hzv (LinearMap.congr_fun h ⟨z,hz⟩)
  have ha0v : edgeVelocity X (J a0)≠0 := by
    rw [(hJ a0).2]
    exact fun e => ha0nz (Subtype.ext e)
  exact ⟨J a0,v1,(hJ a0).1,hv1,ha0v,hkill,
    vertexBlock_bijective_of_nonzero hM862 hsmall hp hspan hK0 v1 hv1 hL1⟩

end Sphere.Proofs.M863Work
