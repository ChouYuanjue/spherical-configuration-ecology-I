import SphereWork.M863.TwoForm

/-! Restriction of grouped edge matrices to the zero-mass kernel.
If all allowable velocities vanish on this slice, the two compression forms
force every grouped edge matrix to act there by a scalar. -/
noncomputable section
namespace Sphere.Proofs.M863Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

def radialMap (X : Points 7) : Points 7 →ₗ[ℝ] Vec 7 where
  toFun v i := ⟪X i,v i⟫
  map_add' v u := by
    funext i
    exact inner_add_right _ _ _
  map_smul' a v := by
    funext i
    exact real_inner_smul_right _ _ _

def velocityMap (X : Points 7) : Points 7 →ₗ[ℝ] EdgeSpace 7 where
  toFun := edgeVelocity X
  map_add' v u := by
    funext e
    simp [edgeVelocity,edgeD,inner_add_right,inner_add_left]
    ring
  map_smul' a v := by
    funext e
    simp [edgeVelocity,edgeD,real_inner_smul_right,real_inner_smul_left]
    ring

lemma radialMap_ker (X : Points 7) (v : Points 7) :
    v ∈ (radialMap X).ker ↔ Tangent X v := by
  rw [LinearMap.mem_ker]
  constructor
  · exact fun h i => congrFun h i
  · exact fun h => funext h

lemma gramTangent_eq_map (X : Points 7) :
    gramTangent X = (radialMap X).ker.map (velocityMap X) := by
  unfold gramTangent
  conv_rhs => rw [← Submodule.span_eq ((radialMap X).ker.map (velocityMap X))]
  congr 1
  ext b
  change (∃ v, Tangent X v ∧ b = edgeVelocity X v) ↔ _
  simp only [SetLike.mem_coe,Submodule.mem_map,radialMap_ker]
  exact exists_congr fun v => and_congr_right fun _ => eq_comm

def edgeAction (a : EdgeSpace 7) (z : Vec 7) : Vec 7 :=
  fun i => ∑ j, edgeMatrix a i j*z j

lemma edgeMatrix_add (a b : EdgeSpace 7) (i j : Fin 7) :
    edgeMatrix (a+b) i j=edgeMatrix a i j+edgeMatrix b i j := by
  simp only [edgeMatrix]
  split_ifs <;> simp

lemma edgeMatrix_smul (c : ℝ) (a : EdgeSpace 7) (i j : Fin 7) :
    edgeMatrix (c • a) i j=c*edgeMatrix a i j := by
  simp only [edgeMatrix]
  split_ifs <;> simp

lemma edgeAction_add (a b : EdgeSpace 7) (z : Vec 7) :
    edgeAction (a+b) z = edgeAction a z + edgeAction b z := by
  funext i
  simp only [edgeAction,Pi.add_apply,edgeMatrix_add,add_mul,Finset.sum_add_distrib]

lemma edgeAction_smul (c : ℝ) (a : EdgeSpace 7) (z : Vec 7) :
    edgeAction (c • a) z = c • edgeAction a z := by
  funext i
  simp only [edgeAction,Pi.smul_apply,edgeMatrix_smul,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma edgeAction_sub (a b : EdgeSpace 7) (z : Vec 7) :
    edgeAction (a-b) z = edgeAction a z - edgeAction b z := by
  rw [sub_eq_add_neg,edgeAction_add,show -b = (-1:ℝ) • b by simp, edgeAction_smul]
  simp [sub_eq_add_neg]

lemma edgeMatrix_symmZero (F : Fin 7 → Fin 7 → ℝ)
    (hF : ∀ i j, F i j=F j i) (h0 : ∀ i, F i i=0) (i j : Fin 7) :
    edgeMatrix (fun e => F e.val.1 e.val.2) i j=F i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [edgeMatrix,h]
  · simp [edgeMatrix,h0]
  · simp [edgeMatrix,h,h.not_gt,hF j i]

lemma edgeAction_velocity (X v : Points 7) (hv : Tangent X v) (z : Vec 7) (i : Fin 7) :
    edgeAction (edgeVelocity X v) z i =
      ⟪X i,vertexMap v z⟫ + ⟪v i,vertexMap X z⟫ := by
  have hsym (j k : Fin 7) : edgeD X v j k=edgeD X v k j := by
    unfold edgeD
    rw [real_inner_comm (v k) (X j),real_inner_comm (X k) (v j),add_comm]
  have h0 (j : Fin 7) : edgeD X v j j=0 := by
    unfold edgeD
    rw [real_inner_comm (X j) (v j),hv j,zero_add]
  have hm (j : Fin 7) : edgeMatrix (edgeVelocity X v) i j = edgeD X v i j :=
    edgeMatrix_symmZero (edgeD X v) hsym h0 i j
  unfold edgeAction
  simp_rw [hm]
  simp only [edgeD,vertexMap_apply,inner_sum,real_inner_smul_right,add_mul,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

lemma edgeAction_one (z : Vec 7) (i : Fin 7) :
    edgeAction (fun _ => 1) z i=coeffSum z-z i := by
  simp only [edgeAction,edgeMatrix_const_one,sub_mul,one_mul,Finset.sum_sub_distrib]
  change (∑ j, z j)-(∑ j, identityEntries i j*z j)=(∑ j, z j)-z i
  congr 1
  simp [identityEntries,ite_mul,Finset.sum_ite_eq]

lemma edgeAction_gram (X : Points 7) (hX : Configuration X) (z : Vec 7) (i : Fin 7) :
    edgeAction (gramEdges X) z i=⟪X i,vertexMap X z⟫-z i := by
  simp only [edgeAction,edgeMatrix_gram X hX,sub_mul,Finset.sum_sub_distrib,vertexMap_apply,
    inner_sum,real_inner_smul_right]
  have hd : (∑ j, identityEntries i j*z j)=z i := by simp [identityEntries,ite_mul,Finset.sum_ite_eq]
  rw [hd]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

def edgeDelta (X : Points 7) : EdgeSpace 7 :=
  (fun _ => 1) - gramEdges X

lemma edgeDelta_grouped (X : Points 7) : edgeDelta X ∈ edgeClasses X :=
  (edgeClasses X).sub_mem (const_mem_edgeClasses X 1) (gramEdges_mem_edgeClasses X)

lemma compress_delta (X : Points 7) (hX : Configuration X) :
    compress X (edgeDelta X)=massRestriction X := by
  rw [edgeDelta,map_sub,compress_one,compress_gram X hX]
  abel

lemma edgeAction_delta_zero (X : Points 7) (hX : Configuration X)
    (z : Vec 7) (hz : z∈kernelZeroSum X) : edgeAction (edgeDelta X) z=0 := by
  rw [edgeDelta,edgeAction_sub]
  funext i
  change edgeAction (fun _ => 1) z i-edgeAction (gramEdges X) z i=0
  rw [edgeAction_one,edgeAction_gram X hX]
  have hz1 : vertexMap X z=0 := hz.1
  have hz2 : coeffSum z=0 := hz.2
  rw [hz1,hz2,inner_zero_right,sub_self]

lemma edgeAction_gramTangent_zero {X : Points 7}
    (h : ∀ v, allowedVelocity X v → ∀ z∈kernelZeroSum X, vertexMap v z=0)
    (a : EdgeSpace 7) (h₁ : a ∈ gramTangent X) (h₂ : a ∈ edgeClasses X)
    (z : Vec 7) (hz : z∈kernelZeroSum X) : edgeAction a z=0 := by
  rw [gramTangent_eq_map] at h₁
  obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp h₁
  have tv := (radialMap_ker X v).mp hv
  have hvel : edgeVelocity X v = a := he
  have hvz := h v ⟨tv,hvel.symm ▸ h₂⟩ z hz
  funext i
  rw [← hvel,edgeAction_velocity X v tv]
  have hXz : vertexMap X z=0 := hz.1
  rw [hvz,hXz,inner_zero_right,inner_zero_right,zero_add]
  rfl

lemma scalar_group_action (X : Points 7) (hX : Configuration X) (hX' : FullRank X)
    (hspan : (twoFormMap X).range=compressedRange X)
    (hkill : ∀ v, allowedVelocity X v → ∀ z∈kernelZeroSum X, vertexMap v z=0)
    (a : EdgeSpace 7) (ha : a∈edgeClasses X) :
    ∃ c : ℝ, ∀ z∈kernelZeroSum X, edgeAction a z = c • z := by
  have hm : compress X a ∈ compressedRange X := LinearMap.mem_range.mpr ⟨⟨a,ha⟩,rfl⟩
  rw [← hspan] at hm
  obtain ⟨c,hc⟩ := LinearMap.mem_range.mp hm
  have hc' : compress X a =
      c.1 • metricRestriction X + c.2 • massRestriction X := hc.symm
  let b : EdgeSpace 7 := a + c.1 • (fun _ => 1) - (c.1+c.2) • edgeDelta X
  have hb : b∈edgeClasses X :=
    (edgeClasses X).sub_mem ((edgeClasses X).add_mem ha
      ((edgeClasses X).smul_mem _ (const_mem_edgeClasses X 1)))
      ((edgeClasses X).smul_mem _ (edgeDelta_grouped X))
  have hz : compress X b=0 := by
    rw [show b=a+c.1 • (fun _ : ChordIndex 7 => (1:ℝ))-(c.1+c.2) • edgeDelta X from rfl,
      map_sub,map_add,map_smul,map_smul,hc',compress_one,compress_delta X hX]
    module
  have htb : b ∈ gramTangent X := by
    rw [← compress_ker_eq_gramTangent X hX']
    exact LinearMap.mem_ker.mpr hz
  refine ⟨c.1,fun z hz' => ?_⟩
  have hb0 := edgeAction_gramTangent_zero hkill b htb hb z hz'
  change edgeAction (a+c.1 • (fun _ : ChordIndex 7 => (1:ℝ))-(c.1+c.2) • edgeDelta X) z=0 at hb0
  rw [edgeAction_sub,edgeAction_add,edgeAction_smul,edgeAction_smul,
    edgeAction_delta_zero X hX z hz',smul_zero,sub_zero] at hb0
  have himg : edgeAction (fun _ => 1) z = -z := by
    funext i
    have h0 : coeffSum z=0 := hz'.2
    rw [edgeAction_one,h0,zero_sub]
    rfl
  rw [himg,smul_neg] at hb0
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hb0)

end Sphere.Proofs.M863Work
