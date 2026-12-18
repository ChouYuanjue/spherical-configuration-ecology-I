import SphereWork.M864.TangentKernel
import SphereWork.M864.CircleCap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Coefficient kernel geometry: dimensions 4 and 3, and a nonzero-mass
orthogonal complement to the zero-mass slice. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma fullRank_of_small (hM855 : M855) (X : Points 7) (hX : smallSeven X) :
    FullRank X := by
  let I : Fin 4 → Fin 7 := Fin.castLE (by decide : 4≤7)
  have h := (hM855 X hX).2.1 I (Fin.castLE_injective _)
  unfold FullRank at h ⊢
  apply top_unique
  rw [← h]
  exact Submodule.span_mono (by
    rintro _ ⟨i,rfl⟩
    exact ⟨I i,rfl⟩)

lemma kernel_finrank_four (X : Points 7) (hX : FullRank X) :
    Module.finrank ℝ (kernelSpace X) = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker (vertexMap X)
  rw [LinearMap.range_eq_top.mpr (vertexMap_surjective X hX),finrank_top,
    finrank_euclideanSpace_fin,Module.finrank_fin_fun] at h
  change 3 + Module.finrank ℝ (kernelSpace X) = 7 at h
  omega

lemma coeffSum_basis (i : Fin 7) : coeffSum (coeffBasis i) = 1 := by
  classical
  change (∑ j, if j=i then (1:ℝ) else 0)=1
  simp

lemma mass_nonzero_on_kernel (X : Points 7) (hsmall : smallSeven X) (hX : FullRank X) :
    ∃ z : Vec 7, z ∈ kernelSpace X ∧ coeffSum z ≠ 0 := by
  by_contra! h
  obtain ⟨G,hG⟩ := LinearMap.exists_rightInverse_of_surjective (vertexMap X)
    (LinearMap.range_eq_top.mpr (vertexMap_surjective X hX))
  have hh (x : E) : vertexMap X (G x)=x := LinearMap.congr_fun hG x
  have he (z : Vec 7) : coeffSum z = coeffSum (G (vertexMap X z)) := by
    have hK : z-G (vertexMap X z) ∈ kernelSpace X := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub,hh,sub_self]
    have hz := h _ hK
    rwa [map_sub,sub_eq_zero] at hz
  let A : E →ₗ[ℝ] ℝ := coeffSum.comp G
  let u := xyz (A (basis3 0)) (A (basis3 1)) (A (basis3 2))
  have hu (x : E) : ⟪x,u⟫ = A x := by
    rw [innerCoordinates3]
    change x 0*A (basis3 0) + x 1*A (basis3 1) + x 2*A (basis3 2) = A x
    calc
      _ = A (x 0 • basis3 0 + x 1 • basis3 1 + x 2 • basis3 2) := by
        simp only [map_add,map_smul,smul_eq_mul]
      _ = _ := congrArg A (coordinateExpansion3 x)
  have hp (i : Fin 7) : ⟪X i,u⟫=1 := by
    rw [hu]
    change coeffSum (G (X i))=1
    rw [← vertexMap_basis X i,← he,coeffSum_basis]
  have hu0 : u≠0 := by
    intro hz
    have h0 := hp 0
    rw [hz,inner_zero_right] at h0
    norm_num at h0
  let I : Fin 5 → Fin 7 := Fin.castLE (by decide : 5≤7)
  let D : Points 5 := X ∘ I
  have hD : Configuration D :=
    ⟨hsmall.1.1.comp (Fin.castLE_injective _),fun i => hsmall.1.2 (I i)⟩
  have hcap : MaxLe D sevenCut := by
    intro i j hij
    exact hsmall.2.1 _ _ hij
  exact Cap.no_five_affine_plane D hD hcap u hu0 1 (fun i => hp (I i))

def massOnKernel (X : Points 7) : kernelSpace X →ₗ[ℝ] ℝ :=
  coeffSum.comp (kernelSpace X).subtype

lemma massOnKernel_surjective (X : Points 7)
    (hex : ∃ z : Vec 7, z ∈ kernelSpace X ∧ coeffSum z ≠ 0) :
    Function.Surjective (massOnKernel X) := by
  obtain ⟨z,hz,h0⟩ := hex
  intro c
  refine ⟨(c / coeffSum z) • (⟨z,hz⟩ : kernelSpace X),?_⟩
  rw [map_smul]
  change c / coeffSum z * coeffSum z = c
  exact div_mul_cancel₀ _ h0

lemma zeroSum_finrank_three (X : Points 7) (hX : FullRank X)
    (hex : ∃ z : Vec 7, z ∈ kernelSpace X ∧ coeffSum z ≠ 0) :
    Module.finrank ℝ (kernelZeroSum X)=3 := by
  let K := (massOnKernel X).ker
  let F : K →ₗ[ℝ] kernelZeroSum X :=
    { toFun := fun a => ⟨a.val.val,⟨a.val.property,a.property⟩⟩
      map_add' := fun a b => Subtype.ext rfl
      map_smul' := fun a b => Subtype.ext rfl }
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun y : kernelZeroSum X => (y.val : Vec 7)) h
    · intro a
      have ha : a.val ∈ kernelSpace X ∧ a.val ∈ coeffSum.ker := a.property
      exact ⟨⟨⟨a.val,ha.1⟩,ha.2⟩,Subtype.ext rfl⟩
  have hdim := (LinearEquiv.ofBijective F hF).finrank_eq
  have hr := LinearMap.finrank_range_add_finrank_ker (massOnKernel X)
  rw [LinearMap.range_eq_top.mpr (massOnKernel_surjective X hex),finrank_top,
    Module.finrank_self,kernel_finrank_four X hX] at hr
  change 1 + Module.finrank ℝ K=4 at hr
  omega

lemma coeffDot_symm (z w : Vec 7) : coeffDot z w=coeffDot w z := by
  unfold coeffDot
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma coeffDot_eq_zero {z : Vec 7} (h : coeffDot z z=0) : z=0 := by
  funext i
  have hl := Finset.single_le_sum (fun j (_ : j∈(Finset.univ:Finset (Fin 7))) => mul_self_nonneg (z j))
    (Finset.mem_univ i)
  change z i*z i ≤ coeffDot z z at hl
  rw [h] at hl
  change z i=0
  nlinarith

lemma coeffDot_self_pos {z : Vec 7} (hz : z≠0) : 0 < coeffDot z z := by
  have hn : 0 ≤ coeffDot z z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
  exact lt_of_le_of_ne hn (fun h => hz (coeffDot_eq_zero h.symm))

def dotAgainst (z : Vec 7) : Module.Dual ℝ (Vec 7) where
  toFun w := coeffDot z w
  map_add' u v := by
    simp [coeffDot,mul_add,Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [coeffDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl (fun i _ => by ring)

def dotMap (S : Submodule ℝ (Vec 7)) : S →ₗ[ℝ] Module.Dual ℝ S where
  toFun z := (dotAgainst z.val).comp S.subtype
  map_add' z w := by
    ext u
    change coeffDot (z.val+w.val) u.val = coeffDot z.val u.val + coeffDot w.val u.val
    simp [coeffDot,add_mul,Finset.sum_add_distrib]
  map_smul' c z := by
    ext u
    change coeffDot (c • z.val) u.val = c*coeffDot z.val u.val
    simp [coeffDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma dotMap_surjective (S : Submodule ℝ (Vec 7)) : Function.Surjective (dotMap S) := by
  have hin : Function.Injective (dotMap S) := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    have h := LinearMap.mem_ker.mp hz
    have hz' : coeffDot z.val z.val=0 := LinearMap.congr_fun h z
    exact Subtype.ext (coeffDot_eq_zero hz')
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hin,Subspace.dual_finrank_eq]

lemma orthogonal_mass_vector (X : Points 7)
    (hex : ∃ z : Vec 7, z ∈ kernelSpace X ∧ coeffSum z ≠ 0) :
    ∃ w : Vec 7, w ∈ kernelSpace X ∧ coeffSum w≠0 ∧
      ∀ z ∈ kernelZeroSum X, coeffDot w z=0 := by
  obtain ⟨u,hu,hm⟩ := hex
  let S := kernelZeroSum X
  obtain ⟨v,hv⟩ := dotMap_surjective S ((dotAgainst u).comp S.subtype)
  have hvK : v.val∈kernelSpace X := v.property.1
  have hvZ : coeffSum v.val=0 := v.property.2
  refine ⟨u-v.val,(kernelSpace X).sub_mem hu hvK,?_,?_⟩
  · rw [map_sub,hvZ,sub_zero]
    exact hm
  · intro z hz
    have he : coeffDot v.val z = coeffDot u z := LinearMap.congr_fun hv (⟨z,hz⟩ : S)
    simp only [coeffDot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] at he ⊢
    rw [he,sub_self]

end Sphere.Proofs.M864Work
