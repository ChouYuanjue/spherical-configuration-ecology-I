import SphereWork.M864.KernelGeometry

/-! If the compressed image is at most two-dimensional, second variation
forces one of its two mutually orthogonal velocity blocks to vanish
identically across the entire space of allowable velocities. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

abbrev compressedRange (X : Points 7) := (groupedCompression X).range

def twoFormMap (X : Points 7) :
    (ℝ × ℝ) →ₗ[ℝ] (kernelSet7 X → kernelSet7 X → ℝ) where
  toFun c z w := c.1 * metricRestriction X z w + c.2 * massRestriction X z w
  map_add' c d := by
    funext z w
    change (c.1+d.1)*metricRestriction X z w+(c.2+d.2)*massRestriction X z w =
      (c.1*metricRestriction X z w+c.2*massRestriction X z w) +
      (d.1*metricRestriction X z w+d.2*massRestriction X z w)
    ring
  map_smul' k c := by
    funext z w
    change (k*c.1)*metricRestriction X z w+(k*c.2)*massRestriction X z w =
      k*(c.1*metricRestriction X z w+c.2*massRestriction X z w)
    ring

lemma twoFormMap_range_le (X : Points 7) (hX : Configuration X) :
    (twoFormMap X).range ≤ compressedRange X := by
  rintro _ ⟨c,rfl⟩
  change c.1 • metricRestriction X + c.2 • massRestriction X ∈ compressedRange X
  exact (compressedRange X).add_mem
    ((compressedRange X).smul_mem _ (metric_mem_groupedRange X hX))
    ((compressedRange X).smul_mem _ (mass_mem_groupedRange X hX))

private lemma kernelMemOf (X : Points 7) {z : Vec 7} (hz : z∈kernelSpace X) :
    z ∈ kernelSet7 X := by
  rwa [← kernelSpace_set]

lemma twoFormMap_injective (X : Points 7) {z0 w0 : Vec 7}
    (hz : z0∈kernelZeroSum X) (hz0 : z0≠0)
    (hw : w0∈kernelSpace X) (hw0 : coeffSum w0≠0) :
    Function.Injective (twoFormMap X) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro c hc
  have he := LinearMap.mem_ker.mp hc
  let z : kernelSet7 X := ⟨z0,kernelMemOf X hz.1⟩
  let w : kernelSet7 X := ⟨w0,kernelMemOf X hw⟩
  have hz' : coeffSum z0=0 := hz.2
  have e1 := congrFun (congrFun he z) z
  change c.1 * coeffDot z0 z0 + c.2*(coeffSum z0*coeffSum z0)=0 at e1
  rw [hz',mul_zero,mul_zero,add_zero] at e1
  have hc1 : c.1=0 := (mul_eq_zero.mp e1).resolve_right (ne_of_gt (coeffDot_self_pos hz0))
  have e2 := congrFun (congrFun he w) w
  change c.1 * coeffDot w0 w0 + c.2*(coeffSum w0*coeffSum w0)=0 at e2
  rw [hc1,zero_mul,zero_add] at e2
  have hc2 : c.2=0 := (mul_eq_zero.mp e2).resolve_right (mul_ne_zero hw0 hw0)
  exact Prod.ext hc1 hc2

lemma compressedRange_eq_two (X : Points 7) (hX : Configuration X)
    {z0 w0 : Vec 7} (hz : z0∈kernelZeroSum X) (hz0 : z0≠0)
    (hw : w0∈kernelSpace X) (hw0 : coeffSum w0≠0)
    (hr : Module.finrank ℝ (compressedRange X) ≤ 2) :
    (twoFormMap X).range=compressedRange X := by
  have hl := twoFormMap_range_le X hX
  have hi := twoFormMap_injective X hz hz0 hw hw0
  have h2 : Module.finrank ℝ (twoFormMap X).range=2 := by
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Module.finrank_prod,Module.finrank_self]
  apply Submodule.eq_of_le_of_finrank_eq hl
  have hle := Submodule.finrank_mono hl
  omega

def allowedVelocity (X v : Points 7) : Prop :=
  Tangent X v ∧ edgeVelocity X v ∈ edgeClasses X

lemma allowedVelocity_add {X v u : Points 7}
    (hv : allowedVelocity X v) (hu : allowedVelocity X u) :
    allowedVelocity X (v+u) := by
  constructor
  · intro i
    change ⟪X i,v i+u i⟫=0
    rw [inner_add_right,hv.1 i,hu.1 i,zero_add]
  · have he : edgeVelocity X (v+u)=edgeVelocity X v + edgeVelocity X u := by
      funext e
      simp [edgeVelocity,edgeD,inner_add_left,inner_add_right]
      ring
    rw [he]
    exact (edgeClasses X).add_mem hv.2 hu.2

lemma vertexMap_add_field (v u : Points 7) (z : Vec 7) :
    vertexMap (v+u) z = vertexMap v z + vertexMap u z := by
  simp only [vertexMap_apply,Pi.add_apply,smul_add,Finset.sum_add_distrib]

lemma allowed_second_form (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (hspan : (twoFormMap X).range=compressedRange X)
    (v : Points 7) (hv : allowedVelocity X v) :
    ∃ a b : ℝ, ∀ z w, z ∈ kernelSpace X → w ∈ kernelSpace X →
      2*⟪vertexMap v z,vertexMap v w⟫ =
        a*coeffDot z w + b*(coeffSum z*coeffSum w) := by
  obtain ⟨c,hc,he⟩ := hM862 X hsmall hp v hv.1 hv.2
  have hm : compress X c ∈ compressedRange X :=
    LinearMap.mem_range.mpr ⟨⟨c,hc⟩,rfl⟩
  rw [← hspan] at hm
  obtain ⟨ab,hab⟩ := LinearMap.mem_range.mp hm
  refine ⟨ab.1,ab.2,fun z w hz hw => ?_⟩
  let z' : kernelSet7 X := ⟨z,kernelMemOf X hz⟩
  let w' : kernelSet7 X := ⟨w,kernelMemOf X hw⟩
  have eq := congrFun (congrFun hab z') w'
  change ab.1*coeffDot z w+ab.2*(coeffSum z*coeffSum w)=edgeBilinear c z w at eq
  rw [eq,he z z'.property w w'.property]
  rfl

lemma inner_self_zero_vec {x : E} (h : ⟪x,x⟫ = 0) : x=0 := by
  apply norm_eq_zero.mp
  have hh : ‖x‖^2=0 := by rwa [←real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg x]

lemma velocity_dichotomy (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (hspan : (twoFormMap X).range=compressedRange X)
    (hK0 : Module.finrank ℝ (kernelZeroSum X)=3)
    {w : Vec 7} (hw : w∈kernelSpace X)
    (hwo : ∀ z∈kernelZeroSum X, coeffDot w z=0)
    (v : Points 7) (hv : allowedVelocity X v) :
    (∀ z∈kernelZeroSum X, vertexMap v z=0) ∨ vertexMap v w=0 := by
  obtain ⟨a,b,hab⟩ := allowed_second_form hM862 hsmall hp hspan v hv
  by_cases ha : a=0
  · left
    intro z hz
    have h := hab z z hz.1 hz.1
    have hz' : coeffSum z=0 := hz.2
    rw [ha,hz',zero_mul,mul_zero,mul_zero,zero_add] at h
    exact inner_self_zero_vec (by linarith only [h])
  · right
    let L : kernelZeroSum X →ₗ[ℝ] E := (vertexMap v).comp (kernelZeroSum X).subtype
    have hL : Function.Injective L := by
      apply LinearMap.ker_eq_bot.mp
      apply (Submodule.eq_bot_iff _).mpr
      intro z hz
      have hz0 : vertexMap v z.val=0 := LinearMap.mem_ker.mp hz
      have h := hab z.val z.val z.property.1 z.property.1
      have hmass : coeffSum z.val=0 := z.property.2
      rw [hz0,hmass,inner_zero_left,mul_zero,mul_zero,mul_zero,add_zero] at h
      exact Subtype.ext (coeffDot_eq_zero ((mul_eq_zero.mp h.symm).resolve_left ha))
    have hsurj : Function.Surjective L := by
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hL,hK0,finrank_euclideanSpace_fin]
    obtain ⟨z,hz⟩ := hsurj (vertexMap v w)
    change vertexMap v z.val=vertexMap v w at hz
    have h := hab w z.val hw z.property.1
    have hmass : coeffSum z.val=0 := z.property.2
    rw [hz,hwo z.val z.property,hmass,mul_zero,mul_zero,mul_zero,zero_add] at h
    exact inner_self_zero_vec (by linarith only [h])

lemma velocity_global_dichotomy (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (hspan : (twoFormMap X).range=compressedRange X)
    (hK0 : Module.finrank ℝ (kernelZeroSum X)=3)
    {w : Vec 7} (hw : w∈kernelSpace X)
    (hwo : ∀ z∈kernelZeroSum X, coeffDot w z=0) :
    (∀ v, allowedVelocity X v → ∀ z∈kernelZeroSum X, vertexMap v z=0) ∨
      (∀ v, allowedVelocity X v → vertexMap v w=0) := by
  by_cases he : ∀ v, allowedVelocity X v → ∀ z∈kernelZeroSum X, vertexMap v z=0
  · exact Or.inl he
  right
  push_neg at he
  obtain ⟨v,hv,z,hz,hvz⟩ := he
  have h (u : Points 7) (hu : allowedVelocity X u) :=
    velocity_dichotomy hM862 hsmall hp hspan hK0 hw hwo u hu
  have hvw := (h v hv).resolve_left (fun h => hvz (h _ hz))
  intro u hu
  by_contra huw
  have huz := ((h u hu).resolve_right huw) z hz
  rcases h (v+u) (allowedVelocity_add hv hu) with hh|hh
  · have h' := hh z hz
    rw [vertexMap_add_field,huz,add_zero] at h'
    exact hvz h'
  · rw [vertexMap_add_field,hvw,zero_add] at hh
    exact huw hh

end Sphere.Proofs.M864Work
