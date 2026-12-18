import SphereWork.M863.GramLine

/-! Gram equalities and stabilizer transport. Label-action helpers are
adapted from the verified M629 proof (qq290637843, PR #813, CC BY-NC 4.0). -/
noncomputable section
namespace Sphere.Proofs.M863Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Topology
open Filter

lemma iso_eq_one_of_labels {n : ℕ} {X : Points n} (hs : FullRank X) (f : O)
    (hf : ∀ i, f (X i) = X i) : f = 1 := by
  let D : E →ₗ[ℝ] E := f.toLinearEquiv.toLinearMap - LinearMap.id
  have hker : Submodule.span ℝ (Set.range X) ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (X i) - X i = 0
    simp [hf i]
  rw [show Submodule.span ℝ (Set.range X) = ⊤ from hs] at hker
  apply LinearIsometryEquiv.ext
  intro x
  have h : x ∈ LinearMap.ker D := hker (Submodule.mem_top : x ∈ ⊤)
  change f x - x = 0 at h
  exact sub_eq_zero.mp h

lemma labels_of_preserves {n : ℕ} {X : Points n} (hx : Configuration X) (f : O)
    (hf : Preserves X f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (X i) = X (σ i) := by
  classical
  have hr (i : Fin n) : ∃ j, f (X i) = X j := by
    have hm : f (X i) ∈ f '' Set.range X := ⟨X i, Set.mem_range_self i,rfl⟩
    rw [hf] at hm
    obtain ⟨j,hj⟩ := hm
    exact ⟨j,hj.symm⟩
  choose σ hσ using hr
  have hinj : Function.Injective σ := by
    intro i j h
    apply hx.1
    apply f.injective
    rw [hσ i,hσ j,h]
  exact ⟨Equiv.ofBijective σ ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩,hσ⟩

lemma preserves_of_labels {n : ℕ} (X : Points n) (f : E → E) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, f (X i) = X (σ i)) : Preserves X f := by
  ext y
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨σ i,(hσ i).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := σ.surjective j
    exact ⟨X i,Set.mem_range_self i,(hσ i).trans (congrArg X hi)⟩


def sameGrouping (X Y : Points 7) : Prop :=
  ∀ e f, gramEdges X e=gramEdges X f ↔ gramEdges Y e=gramEdges Y f

lemma sameGrouping_symm {X Y : Points 7} (h : sameGrouping X Y) :
    sameGrouping Y X := fun e f => (h e f).symm

lemma edgeClasses_same {X Y : Points 7} (h : sameGrouping X Y) :
    edgeClasses X=edgeClasses Y := by
  unfold edgeClasses constantOnEdges
  congr 1
  ext b
  constructor
  · intro hb e f ef
    exact hb e f ((h e f).mpr ef)
  · intro hb e f ef
    exact hb e f ((h e f).mp ef)

/-- The same coefficient bilinear form is induced by equal ordered Grams. -/
lemma vertexPair_eq {X Y : Points 7} (h : ∀ i j, ⟪X i,X j⟫=⟪Y i,Y j⟫)
    (z w : Vec 7) : ⟪vertexMap X z,vertexMap X w⟫=⟪vertexMap Y z,vertexMap Y w⟫ := by
  rw [vertexMap_apply,vertexMap_apply,vertexMap_apply,vertexMap_apply,
    ← matrixForm_of_dot X X z w,← matrixForm_of_dot Y Y z w]
  simp_rw [h]

lemma vertexKernel_same {X Y : Points 7}
    (h : ∀ i j, ⟪X i,X j⟫=⟪Y i,Y j⟫) (z : Vec 7) :
    vertexMap X z=0 ↔ vertexMap Y z=0 := by
  have he := vertexPair_eq h z z
  constructor
  · intro hz
    rw [hz,inner_zero_left] at he
    exact inner_self_zero_vec he.symm
  · intro hz
    rw [hz,inner_zero_left] at he
    exact inner_self_zero_vec he

/-- An equality of ordered Gram arrays realizes the exact labels, with no
uncontrolled relabeling. -/
lemma equalGram_isometry {X Y : Points 7} (hX : FullRank X)
    (h : ∀ i j, ⟪X i,X j⟫=⟪Y i,Y j⟫) : ∃ Q : O, ∀ i, Q (X i)=Y i := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective (vertexMap X)
    (LinearMap.range_eq_top.mpr (vertexMap_surjective X hX))
  have hr (x : E) : vertexMap X (R x)=x := LinearMap.congr_fun hR x
  let L : E →ₗ[ℝ] E := (vertexMap Y).comp R
  have hn (x : E) : ‖L x‖=‖x‖ := by
    have hh := vertexPair_eq h (R x) (R x)
    rw [hr] at hh
    change ⟪x,x⟫=⟪L x,L x⟫ at hh
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg x,norm_nonneg (L x)]
  let Q := (⟨L,hn⟩ : E →ₗᵢ[ℝ] E).toLinearIsometryEquiv rfl
  refine ⟨Q,fun i => ?_⟩
  have hx : vertexMap X (coeffBasis i - R (X i))=0 := by
    rw [map_sub,vertexMap_basis,hr,sub_self]
  have hy := (vertexKernel_same h _).mp hx
  rw [map_sub,vertexMap_basis,sub_eq_zero] at hy
  exact hy.symm

def unorderedEdge (i j : Fin 7) (h : i≠j) : ChordIndex 7 :=
  if e : i<j then ⟨(i,j),e⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt e) h.symm⟩

lemma gramEdges_unordered (X : Points 7) (i j : Fin 7) (h : i≠j) :
    gramEdges X (unorderedEdge i j h)=⟪X i,X j⟫ := by
  unfold unorderedEdge
  split
  · rfl
  · exact real_inner_comm _ _

lemma trivial_of_sameGrouping {X Y : Points 7}
    (hx : Configuration X) (hy : Configuration Y) (xh : FullRank X) (yh : FullRank Y)
    (h : sameGrouping X Y) (ht : Trivial X) : Trivial Y := by
  ext g
  constructor
  · rintro ⟨⟨Q,rfl⟩,hp⟩
    obtain ⟨σ,hσ⟩ := labels_of_preserves hy Q hp
    let V : Points 7 := X ∘ σ
    have hv (i j : Fin 7) : ⟪X i,X j⟫=⟪V i,V j⟫ := by
      by_cases hij : i=j
      · subst j
        simp only [real_inner_self_eq_norm_sq,hx.2,one_pow, V,Function.comp_apply]
      have hef : gramEdges Y (unorderedEdge i j hij) =
          gramEdges Y (unorderedEdge (σ i) (σ j) (fun e => hij (σ.injective e))) := by
        rw [gramEdges_unordered,gramEdges_unordered,← hσ i,← hσ j]
        exact (LinearIsometry.inner_map_map Q.toLinearIsometry _ _).symm
      have he := (h _ _).mpr hef
      rwa [gramEdges_unordered,gramEdges_unordered] at he
    obtain ⟨R,hR⟩ := equalGram_isometry xh hv
    have hRpres := preserves_of_labels X R σ hR
    have hRG : (R : E → E) ∈ FullGroup X := ⟨⟨R,rfl⟩,hRpres⟩
    have hr : (R : E → E)=id := by
      rw [ht] at hRG
      exact hRG
    have hi (i : Fin 7) : σ i=i := hx.1 (by
      have he := hR i
      change R (X i)=X (σ i) at he
      rw [hr] at he
      exact he.symm)
    have hQ : Q=1 := iso_eq_one_of_labels yh Q (fun i => (hσ i).trans (congrArg Y (hi i)))
    rw [hQ]
    rfl
  · intro h
    have he : g=id := h
    rw [he]
    exact ⟨⟨1,rfl⟩,by simp [Preserves]⟩

lemma gramEdges_le_iff (X : Points 7) (r : ℝ) :
    MaxLe X r ↔ ∀ e : ChordIndex 7, gramEdges X e ≤ r := by
  constructor
  · exact fun h e => h _ _ e.property
  · exact fun h i j hij => h ⟨(i,j),hij⟩

lemma eventual_grouping_unchanged {X : Points 7} {a : EdgeSpace 7}
    (ha : a∈edgeClasses X) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ e f : ChordIndex 7,
      ((gramEdges X+t • a) e=(gramEdges X+t • a) f) ↔ gramEdges X e=gramEdges X f := by
  classical
  have h (p : ChordIndex 7 × ChordIndex 7) : ∀ᶠ t in 𝓝 (0:ℝ),
      ((gramEdges X+t • a) p.1=(gramEdges X+t • a) p.2) ↔ gramEdges X p.1=gramEdges X p.2 := by
    by_cases hp : gramEdges X p.1=gramEdges X p.2
    · exact Filter.Eventually.of_forall (fun t => by
        have hA := (mem_edgeClass_iff X a).mp ha _ _ hp
        simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp,hA])
    · have h₁ : Continuous (fun t : ℝ => gramEdges X p.1+t*a p.1) := by fun_prop
      have h₂ : Continuous (fun t : ℝ => gramEdges X p.2+t*a p.2) := by fun_prop
      have ho := (isClosed_eq h₁ h₂).isOpen_compl
      have h0 : (0:ℝ) ∈ {t : ℝ | gramEdges X p.1 + t*a p.1 ≠ gramEdges X p.2 + t*a p.2} := by
        simpa using hp
      filter_upwards [ho.mem_nhds h0] with t ht
      change (gramEdges X p.1+t*a p.1=gramEdges X p.2+t*a p.2) ↔ _
      exact iff_of_false ht hp
  exact (Filter.eventually_all.mpr h).mono (fun _ ht e f => ht (e,f))

/-- Put an exact lifted Gram displacement back into the permitted analytical
family. One sign of the displacement preserves all active cap constraints. -/
lemma persistent_gram_displacement (hM854 : M854) {X v : Points 7}
    (hsmall : smallSeven X) (hX : FullRank X) (hp : persistentAt X)
    (hv : allowedVelocity X v) (hkill : ∀ z∈kernelSpace X,vertexMap v z=0) :
    ∃ T : Points 7, smallSeven T ∧ FullRank T ∧ persistentAt T ∧ sameGrouping X T ∧
      ∃ t : ℝ, t≠0 ∧ gramEdges T=gramEdges X+t • edgeVelocity X v := by
  classical
  let a := edgeVelocity X v
  obtain ⟨Z,hZc,hZ0,hZ⟩ := gram_line_path hsmall.1 hX hv.1 hkill
  obtain ⟨m,U,Y,f,c,hf,hc,he⟩ := hp
  have hlocal := (hM854 7 m U Y f hf c hc).1
  rw [← he] at hlocal
  have hlocalZ : ∀ᶠ t in 𝓝 (0:ℝ), Configuration (Z t) → gramEdges (Z t)∈edgeClasses X →
      ∃ b∈U, gramEdges (Y b)=gramEdges (Z t) := by
    have ht : Tendsto Z (𝓝 (0:ℝ)) (𝓝 X) := hZ0 ▸ hZc.continuousAt
    exact ht.eventually hlocal
  let sign : ℝ := if ∃ e : ChordIndex 7, gramEdges X e=sevenCut ∧ 0<a e then -1 else 1
  have hsign : sign ≠ 0 := by unfold sign; split <;> norm_num
  have hs (e : ChordIndex 7) (he' : gramEdges X e=sevenCut) : sign*a e ≤ 0 := by
    unfold sign
    split
    · rename_i hh
      obtain ⟨d,hd,hda⟩ := hh
      have hA := (mem_edgeClass_iff X a).mp hv.2 e d (he'.trans hd.symm)
      rw [hA]
      nlinarith
    · rename_i hh
      have hA : ¬0<a e := fun h => hh ⟨e,he',h⟩
      linarith
  have nearly (e : ChordIndex 7) : ∀ᶠ s in 𝓝 (0:ℝ),
      gramEdges X e < sevenCut → gramEdges X e+(sign*s)*a e < sevenCut := by
    by_cases he' : gramEdges X e<sevenCut
    · have hcont : Continuous fun s : ℝ => gramEdges X e+(sign*s)*a e := by fun_prop
      have h0 : (gramEdges X e+(sign*0)*a e)<sevenCut := by simpa using he'
      exact (hcont.continuousAt.eventually (gt_mem_nhds h0)).mono (fun _ ht _ => ht)
    · exact Filter.Eventually.of_forall (fun _ h => (he' h).elim)
  have hZsign : Tendsto (fun s : ℝ => sign*s) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have hct : Continuous fun s : ℝ => sign*s := by fun_prop
    have h0 : sign*(0:ℝ)=0 := mul_zero _
    have hct' : Tendsto (fun s : ℝ => sign*s) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
      simpa only [h0] using hct.tendsto (0:ℝ)
    exact hct'.mono_left nhdsWithin_le_nhds
  have hsmallS : ∀ᶠ s in 𝓝[>] (0:ℝ), 0<s ∧
      (∀ e : ChordIndex 7, gramEdges X e<sevenCut → gramEdges X e+(sign*s)*a e<sevenCut) ∧
      (Configuration (Z (sign*s)) ∧ gramEdges (Z (sign*s))=gramEdges X+(sign*s) • a) ∧
      (∀ e f : ChordIndex 7, ((gramEdges X+(sign*s) • a) e=(gramEdges X+(sign*s) • a) f) ↔
        gramEdges X e=gramEdges X f) ∧
      (Configuration (Z (sign*s)) → gramEdges (Z (sign*s))∈edgeClasses X →
        ∃ b∈U, gramEdges (Y b)=gramEdges (Z (sign*s))) := by
    filter_upwards [self_mem_nhdsWithin, (Filter.eventually_all.mpr nearly).filter_mono nhdsWithin_le_nhds,
      hZsign.eventually hZ,hZsign.eventually (eventual_grouping_unchanged hv.2),
      hZsign.eventually hlocalZ] with s hpos hn hZ' hgroup hY'
    exact ⟨hpos,hn,hZ',hgroup,hY'⟩
  obtain ⟨s,hpos,hn,⟨hconfig,hZg⟩,hgroup,hY'⟩ := hsmallS.exists
  have ha : gramEdges (Z (sign*s))∈edgeClasses X := by
    rw [hZg]
    exact (edgeClasses X).add_mem (gramEdges_mem_edgeClasses X) ((edgeClasses X).smul_mem _ hv.2)
  obtain ⟨b,hb,hbZ⟩ := hY' hconfig ha
  have hgrp : sameGrouping X (Y b) := by
    intro e l
    rw [hbZ,hZg]
    exact (hgroup e l).symm
  have hGrouping : stableGrouping U Y b := by
    refine ⟨hb,fun e l eh => ?_⟩
    have eh' := (hgrp e l).mpr eh
    rw [he] at eh'
    exact hc.2 _ _ eh'
  have hy := (hf.2.2.2 b hb).2.1
  have hyfull := (hf.2.2.2 b hb).2.2.1
  have hmax : MaxLe (Y b) sevenCut := (gramEdges_le_iff _ _).mpr (by
    intro e
    rw [hbZ,hZg]
    change gramEdges X e+(sign*s)*a e≤sevenCut
    have hc' := (gramEdges_le_iff _ _).mp hsmall.2.1 e
    rcases hc'.eq_or_lt with he'|he'
    · have hp' := mul_nonpos_of_nonpos_of_nonneg (hs e he') hpos.le
      rw [he']
      nlinarith only [hp']
    · exact (hn e he').le)
  have htriv := trivial_of_sameGrouping hsmall.1 hy hX hyfull hgrp hsmall.2.2
  exact ⟨Y b,⟨hy,hmax,htriv⟩,hyfull,⟨m,U,Y,f,b,hf,hGrouping,rfl⟩,hgrp,
    sign*s,mul_ne_zero hsign hpos.ne',hbZ.trans hZg⟩

end Sphere.Proofs.M863Work
