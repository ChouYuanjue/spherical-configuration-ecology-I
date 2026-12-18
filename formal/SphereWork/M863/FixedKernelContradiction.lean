import SphereWork.M863.GramGrouping
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The second vanishing velocity block is incompatible with a nonzero
fixed-kernel Gram displacement. Comparing the two conformal velocity
representations makes the induced map on the point span itself conformal;
unit diagonals force that map to be an isometry. -/
noncomputable section
namespace Sphere.Proofs.M863Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma edgeD_symmetric (X v : Points 7) (i j : Fin 7) :
    edgeD X v i j=edgeD X v j i := by
  unfold edgeD
  rw [real_inner_comm (v j) (X i),real_inner_comm (X j) (v i),add_comm]

lemma edgeD_diagonal {X v : Points 7} (hv : Tangent X v) (i : Fin 7) :
    edgeD X v i i=0 := by
  unfold edgeD
  rw [real_inner_comm (X i) (v i),hv i,zero_add]

lemma vertexPair_edgeD (X v : Points 7) (z w : Vec 7) :
    matrixForm (edgeD X v) z w =
      ⟪vertexMap v z,vertexMap X w⟫ + ⟪vertexMap X z,vertexMap v w⟫ := by
  simp only [matrixForm,edgeD,mul_add,Finset.sum_add_distrib,matrixForm_of_dot,vertexMap_apply]

lemma edgeD_eq_of_edgeVelocity_eq {X Y v u : Points 7}
    (hv : Tangent X v) (hu : Tangent Y u)
    (h : edgeVelocity X v=edgeVelocity Y u) (i j : Fin 7) :
    edgeD X v i j=edgeD Y u i j := by
  rcases lt_trichotomy i j with hlt|rfl|hlt
  · exact congrFun h ⟨(i,j),hlt⟩
  · rw [edgeD_diagonal hv,edgeD_diagonal hu]
  · rw [edgeD_symmetric X v i j,edgeD_symmetric Y u i j]
    exact congrFun h ⟨(j,i),hlt⟩

lemma gram_line_full_entries {X Y v : Points 7} (hx : Configuration X)
    (hy : Configuration Y) (hv : Tangent X v) {t : ℝ}
    (h : gramEdges Y = gramEdges X + t • edgeVelocity X v) (i j : Fin 7) :
    ⟪Y i,Y j⟫=⟪X i,X j⟫+t*edgeD X v i j := by
  rcases lt_trichotomy i j with hlt|rfl|hlt
  · exact congrFun h ⟨(i,j),hlt⟩
  · rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hy.2,hx.2,
      edgeD_diagonal hv,mul_zero,add_zero]
  · rw [real_inner_comm (Y j) (Y i),real_inner_comm (X j) (X i),edgeD_symmetric X v i j]
    exact congrFun h ⟨(j,i),hlt⟩

lemma gram_line_same_kernel {X Y v : Points 7} (hx : Configuration X)
    (hy : Configuration Y) (hx' : FullRank X) (hy' : FullRank Y)
    (hv : Tangent X v) (hvK : ∀ z∈kernelSpace X,vertexMap v z=0) {t : ℝ}
    (h : gramEdges Y = gramEdges X + t • edgeVelocity X v) :
    kernelSpace X=kernelSpace Y := by
  have he (z w : Vec 7) : ⟪vertexMap Y z,vertexMap Y w⟫ =
      ⟪vertexMap X z,vertexMap X w⟫+
        t*(⟪vertexMap v z,vertexMap X w⟫ + ⟪vertexMap X z,vertexMap v w⟫) := by
    have hF : matrixForm (fun i j => ⟪Y i,Y j⟫) z w =
        matrixForm (fun i j => ⟪X i,X j⟫) z w + t*matrixForm (edgeD X v) z w := by
      unfold matrixForm
      simp_rw [gram_line_full_entries hx hy hv h]
      simp only [mul_add, Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [vertexPair_edgeD] at hF
    simp only [matrixForm,matrixForm_of_dot,←vertexMap_apply] at hF
    exact hF
  have hle : kernelSpace X≤kernelSpace Y := by
    intro z hz
    have hxz : vertexMap X z=0 := hz
    have hV := hvK z hz
    have hh := he z z
    simp only [hxz,hV,inner_zero_left,add_zero,mul_zero] at hh
    exact LinearMap.mem_ker.mpr (inner_self_zero_vec hh)
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((kernel_finrank_four X hx').trans (kernel_finrank_four Y hy').symm)

private lemma displacement_compare {X Y v u : Points 7} (hp : FullRank X)
    (hKer : kernelSpace X=kernelSpace Y) (hv : Tangent X v) (hu : Tangent Y u)
    (hev : edgeVelocity X v=edgeVelocity Y u) :
    ∃ S : E →ₗ[ℝ] E, (∀ z, S (vertexMap X z)=vertexMap Y z) ∧
      ∀ x z, z∈kernelSpace X → ⟪S x,vertexMap u z⟫=⟪x,vertexMap v z⟫ := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective (vertexMap X)
    (LinearMap.range_eq_top.mpr (vertexMap_surjective X hp))
  have hr (x : E) : vertexMap X (R x)=x := LinearMap.congr_fun hR x
  let S := (vertexMap Y).comp R
  refine ⟨S,fun z => ?_,fun x z hz => ?_⟩
  · have hk : z-R (vertexMap X z) ∈ kernelSpace X := LinearMap.mem_ker.mpr
      (by rw [map_sub,hr,sub_self])
    rw [hKer] at hk
    have hh := LinearMap.mem_ker.mp hk
    rw [map_sub,sub_eq_zero] at hh
    exact hh.symm
  · have h' : z∈kernelSpace Y := hKer ▸ hz
    have he : matrixForm (edgeD X v) (R x) z = matrixForm (edgeD Y u) (R x) z := by
      unfold matrixForm
      simp_rw [edgeD_eq_of_edgeVelocity_eq hv hu hev]
    rw [vertexPair_edgeD,vertexPair_edgeD] at he
    have hzX : vertexMap X z=0 := hz
    have hzY : vertexMap Y z=0 := h'
    rw [hzX,hzY,inner_zero_right,inner_zero_right,zero_add,zero_add,hr] at he
    exact he.symm

/-- Two conformal realizations of the same tangent column induce a conformal
change of the point span.  This uses pairings rather than an inverse formula. -/
private lemma compare_conformal {X : Points 7} (S : E →ₗ[ℝ] E)
    (A B : kernelZeroSum X →ₗ[ℝ] E) (hA : Function.Surjective A) (hB : Function.Surjective B)
    {a b : ℝ} (hb : b≠0)
    (gA : ∀ z w, 2*⟪A z,A w⟫ = a*coeffDot z.val w.val)
    (gB : ∀ z w, 2*⟪B z,B w⟫ = b*coeffDot z.val w.val)
    (hcross : ∀ x z, ⟪S x,B z⟫=⟪x,A z⟫) :
    ∀ x y, ⟪S x,S y⟫=(a/b)*⟪x,y⟫ := by
  have h (z : kernelZeroSum X) : S (A z)=(a/b) • B z := by
    apply ext_inner_right ℝ
    intro y
    obtain ⟨w,rfl⟩ := hB y
    rw [hcross,real_inner_smul_left]
    field_simp
    linear_combination (b/2)*(gA z w) - (a/2)*(gB z w)
  intro x y
  obtain ⟨z,rfl⟩ := hA y
  rw [h,real_inner_smul_right,hcross]

lemma mass_branch_impossible (hM854 : M854) (hM857 : M857) (hM862 : M862)
    {X : Points 7} (hx : smallSeven X) (hx' : FullRank X) (hp : persistentAt X)
    (hspan : (twoFormMap X).range=compressedRange X)
    (hdim : Module.finrank ℝ (kernelZeroSum X)=3)
    {w : Vec 7} (hw : w∈kernelSpace X) (hm : coeffSum w≠0)
    (hkill : ∀ v, allowedVelocity X v → vertexMap v w=0)
    (hactive : ∃ v, allowedVelocity X v ∧ ∃ z∈kernelZeroSum X, vertexMap v z≠0) : False := by
  obtain ⟨v0,v1,hv0,hv1,hv0nez,hv0kill,hv1bij⟩ :=
    deformation_velocities hM862 hM857 hx hp hspan hdim hw hm hkill hactive
  obtain ⟨Y,hy,hy',hpy,hgroup,t,ht,hline⟩ :=
    persistent_gram_displacement hM854 hx hx' hp hv0 hv0kill
  have hKer := gram_line_same_kernel hx.1 hy.1 hx' hy' hv0.1 hv0kill hline
  let a1 := edgeVelocity X v1
  have ha1c : a1∈edgeClasses Y := (edgeClasses_same hgroup) ▸ hv1.2
  have ha1k : compress Y a1=0 := by
    funext z w
    have hz : z.val ∈ kernelSet7 X := by rw [←kernelSpace_set,hKer,kernelSpace_set]; exact z.property
    have hw' : w.val ∈ kernelSet7 X := by rw [←kernelSpace_set,hKer,kernelSpace_set]; exact w.property
    have H := congrFun (congrFun (edgeVelocity_compress_zero X v1 hv1.1)
      ⟨z.val,hz⟩) ⟨w.val,hw'⟩
    exact H
  have ha1t : a1∈gramTangent Y := by
    rw [←compress_ker_eq_gramTangent Y hy']
    exact LinearMap.mem_ker.mpr ha1k
  rw [gramTangent_eq_map] at ha1t
  obtain ⟨u,hu0,huE⟩ := Submodule.mem_map.mp ha1t
  have hu : allowedVelocity Y u := ⟨(radialMap_ker Y u).mp hu0,by change velocityMap Y u ∈ edgeClasses Y; rw [huE]; exact ha1c⟩
  have hue : edgeVelocity X v1=edgeVelocity Y u := huE.symm
  obtain ⟨S,hS,hcross⟩ := displacement_compare hx' hKer hv1.1 hu.1 hue
  let A : kernelZeroSum X →ₗ[ℝ] E := (vertexMap v1).comp (kernelZeroSum X).subtype
  let B : kernelZeroSum X →ₗ[ℝ] E := (vertexMap u).comp (kernelZeroSum X).subtype
  have hA : Function.Bijective A := hv1bij
  have hB_i : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    have h := LinearMap.mem_ker.mp hz
    apply hA.1
    rw [map_zero]
    apply ext_inner_left ℝ
    intro x
    have he := hcross x z.val z.property.1
    change ⟪S x,B z⟫=⟪x,A z⟫ at he
    rw [h,inner_zero_right] at he
    rw [inner_zero_right]
    exact he.symm
  have hB : Function.Surjective B := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hB_i,hdim,finrank_euclideanSpace_fin]
  obtain ⟨a,_,ga⟩ := allowed_second_form hM862 hx hp hspan v1 hv1
  have hga (z z' : kernelZeroSum X) : 2*⟪A z,A z'⟫=a*coeffDot z.val z'.val := by
    have he := ga z.val z'.val z.property.1 z'.property.1
    have hz : coeffSum z.val=0 := z.property.2
    simpa only [hz,zero_mul,mul_zero,add_zero] using! he
  obtain ⟨q,hq,he⟩ := hM862 Y hy hpy u hu.1 hu.2
  have hq' : compress X q ∈ compressedRange X :=
    LinearMap.mem_range.mpr ⟨⟨q,(edgeClasses_same hgroup).symm ▸ hq⟩,rfl⟩
  rw [← hspan] at hq'
  obtain ⟨bs,hbs⟩ := LinearMap.mem_range.mp hq'
  let b := bs.1
  have hgb (z z' : kernelZeroSum X) : 2*⟪B z,B z'⟫=b*coeffDot z.val z'.val := by
    have hz : z.val ∈ kernelSet7 X := by rw [←kernelSpace_set]; exact z.property.1
    have hz' : z'.val ∈ kernelSet7 X := by rw [←kernelSpace_set]; exact z'.property.1
    have hu0 : z.val ∈ kernelSet7 Y := by rwa [←kernelSpace_set,←hKer,kernelSpace_set]
    have hu1 : z'.val ∈ kernelSet7 Y := by rwa [←kernelSpace_set,←hKer,kernelSpace_set]
    have hc := congrFun (congrFun hbs ⟨z.val,hz⟩) ⟨z'.val,hz'⟩
    change b*coeffDot z.val z'.val + bs.2*(coeffSum z.val*coeffSum z'.val) =
      edgeBilinear q z.val z'.val at hc
    have hm : coeffSum z.val=0 := z.property.2
    rw [hm,zero_mul,mul_zero,add_zero,he _ hu0 _ hu1] at hc
    exact hc.symm
  have hb : b≠0 := by
    intro hub
    obtain ⟨z,hz⟩ := hB Cap.north
    have h := hgb z z
    rw [hz,hub,zero_mul,real_inner_self_eq_norm_sq,Cap.norm_north,one_pow] at h
    norm_num at h
  have hConf := compare_conformal S A B hA.2 hB hb hga hgb
    (fun x z => hcross x z.val z.property.1)
  have hpairs (i j : Fin 7) : ⟪Y i,Y j⟫=(a/b)*⟪X i,X j⟫ := by
    have hi := hS (coeffBasis i)
    have hj := hS (coeffBasis j)
    rw [vertexMap_basis,vertexMap_basis] at hi hj
    rw [←hi,←hj]
    exact hConf _ _
  have hrho : a/b=1 := by
    have h := hpairs 0 0
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hy.1.2,hx.1.2,one_pow,mul_one] at h
    exact h.symm
  have hg : gramEdges Y=gramEdges X := by
    funext e
    change ⟪Y e.val.1,Y e.val.2⟫=⟪X e.val.1,X e.val.2⟫
    rw [hpairs,hrho,one_mul]
  have h0 : t • edgeVelocity X v0=0 := by
    have hh : gramEdges X + t • edgeVelocity X v0 = gramEdges X + 0 := by
      rw [add_zero,←hline,hg]
    exact add_left_cancel hh
  exact hv0nez ((smul_eq_zero.mp h0).resolve_left ht)

end Sphere.Proofs.M863Work
