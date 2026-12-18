import SphereWork.M860.Stress

/-!
# The common stress space

Restriction to singletons factors through the dual of the common tangent
space. The complement estimate then leaves at least two independent stresses.
-/

namespace Sphere.Proofs.M860
open Sphere.Tasks Module
noncomputable section

private theorem card_edges : Fintype.card C = 21 := by decide

private theorem partition_size (X : V) :
    (repeatedEdges X).ncard + (repeatedEdges X)ᶜ.ncard = 21 := by
  rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, card_edges]

private theorem singleton_class {X : V} {e : C} (he : e ∉ repeatedEdges X) :
    (Pi.single e 1 : EdgeSpace 7) ∈ edgeClasses X := by
  apply Submodule.subset_span
  intro i j hij
  have h : i = e ↔ j = e := by
    constructor
    · rintro rfl
      by_contra hn
      exact he ⟨j,Ne.symm hn,hij⟩
    · rintro rfl
      by_contra hn
      exact he ⟨i,Ne.symm hn,hij.symm⟩
  simp only [Pi.single_apply, h]

theorem repeated_of_nonzero {X : V} {a : EdgeSpace 7} (ha : stressNull X a)
    {e : C} (hne : a e ≠ 0) : e ∈ repeatedEdges X := by
  by_contra h
  have hz : a ⬝ᵥ Pi.single e 1 = 0 := ha.2 _ (singleton_class h)
  rw [dotProduct_single, mul_one] at hz
  exact hne hz

private theorem singleton_bound (hM859 : M859) {X : V} (hx : smallSeven X)
    (hc : noCutVertex X) (hp : preservesClasses X (edgeClasses X)) :
    2 * (repeatedEdges X)ᶜ.ncard ≤ 3 * tangentRank7 X := by
  let H := (repeatedEdges X)ᶜ
  let T := gramTangent X
  let B := blockIntersection X
  let r : T →ₗ[ℝ] (H → ℝ) := LinearMap.pi fun e =>
    (LinearMap.proj e.val).domRestrict T
  let p : T →ₗ[ℝ] Dual ℝ B :=
    B.subtype.dualMap ∘ₗ (dotProductEquiv ℝ C).toLinearMap ∘ₗ T.subtype
  have hker : p.ker ≤ r.ker := by
    intro b hb
    apply LinearMap.mem_ker.mpr
    funext e
    obtain ⟨w,hw,hs,ho⟩ := hp _ (singleton_class e.property)
    have hz : b.val ⬝ᵥ w = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hb) (⟨w,hw,hs⟩ : B)
    have hz' : (Pi.single e.val 1 - w) ⬝ᵥ b.val = 0 := ho _ b.property
    rw [sub_dotProduct, single_dotProduct, one_mul, dotProduct_comm w, hz, sub_zero] at hz'
    exact hz'
  have hle : finrank ℝ r.range ≤ finrank ℝ B := by
    have hp' := p.range.finrank_le
    rw [Subspace.dual_finrank_eq] at hp'
    have hr := r.finrank_range_add_finrank_ker
    have hq := p.finrank_range_add_finrank_ker
    have hm := Submodule.finrank_mono hker
    omega
  let S := Submodule.span ℝ {b : H → ℝ | ∃ v, Tangent X v ∧
    ∀ e, b e = edgeVelocity X v e.val}
  have hS : S ≤ r.range := by
    apply Submodule.span_le.mpr
    rintro b ⟨v,hv,hb⟩
    exact ⟨⟨edgeVelocity X v,Submodule.subset_span ⟨v,hv,rfl⟩⟩, (funext hb).symm⟩
  have hl : 2 * H.ncard ≤ 3 * finrank ℝ S := hM859 X hx hc
  exact hl.trans (Nat.mul_le_mul_left 3 ((Submodule.finrank_mono hS).trans hle))

private theorem class_bound (X : V) :
    2 * finrank ℝ (edgeClasses X) ≤
      (repeatedEdges X).ncard + 2 * (repeatedEdges X)ᶜ.ncard := by
  classical
  let R := (repeatedEdges X).toFinset
  let H := (repeatedEdges X)ᶜ.toFinset
  let g := gramEdges X
  let J := R.image g
  let T := Finset.univ.image g
  have mem (e) : g e ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hclass : finrank ℝ (edgeClasses X) ≤ T.card := by
    let f : (T → ℝ) →ₗ[ℝ] EdgeSpace 7 := LinearMap.pi fun e =>
      LinearMap.proj (⟨g e,mem e⟩ : T)
    have hle : edgeClasses X ≤ f.range := by
      apply Submodule.span_le.mpr
      intro b hb
      have hex (t : T) : ∃ e, g e = t.val := by
        obtain ⟨e,_,he⟩ := Finset.mem_image.mp t.property
        exact ⟨e,he⟩
      choose pick hpick using hex
      refine ⟨fun t => b (pick t),?_⟩
      funext e
      exact hb _ _ (hpick ⟨g e,mem e⟩)
    have hi := (Submodule.finrank_mono hle).trans f.finrank_range_le
    simpa using hi
  have ht : T.card ≤ J.card + H.card := by
    have hi : T ⊆ J ∪ H.image g := by
      intro t ht
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ht
      by_cases he : e ∈ repeatedEdges X
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr he))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr he))
    exact (Finset.card_le_card hi).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))
  have hj : 2 * J.card ≤ R.card := by
    calc
      _ = ∑ _ ∈ J, 2 := by simp [mul_comm]
      _ ≤ ∑ t ∈ J, (R.filter fun e => g e = t).card := by
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨j,hne,heq⟩ := (Set.mem_toFinset.mp he : e ∈ repeatedEdges X)
        have hh : j ∈ R := Set.mem_toFinset.mpr ⟨e,hne.symm,heq.symm⟩
        exact Finset.one_lt_card.mpr ⟨e,Finset.mem_filter.mpr ⟨he,rfl⟩,
          j,Finset.mem_filter.mpr ⟨hh,heq.symm⟩,hne⟩
      _ ≤ R.card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        exact Finset.card_filter_le _ _
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card']
  change _ ≤ R.card + 2 * H.card
  omega

abbrev Op := W →ₗ[ℝ] W

private def matrixOf (X : V) : EdgeSpace 7 →ₗ[ℝ] Op where
  toFun := stress X
  map_add' a b := by
    ext v i
    simp [stress,add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    ext v i
    simp [stress,Finset.mul_sum,mul_assoc]

private theorem matrix_inj (X : V) : Function.Injective (matrixOf X) := by
  intro a b h
  change stress X a = stress X b at h
  funext e
  rw [← entry X a e,h,entry]

private def ofDual (X : V) : Dual ℝ (EdgeSpace 7) →ₗ[ℝ] Op :=
  (matrixOf X).comp (dotProductEquiv ℝ C).symm.toLinearMap

def family (X : V) : Submodule ℝ Op :=
  (gramTangent X ⊔ edgeClasses X).dualAnnihilator.map (ofDual X)

theorem family_mem {X : V} {M : Op} (hm : M ∈ family X) :
    ∃ a, stressNull X a ∧ stress X a = M := by
  obtain ⟨φ,hφ,rfl⟩ := hm
  let a := (dotProductEquiv ℝ C).symm φ
  have he (b) : edgeScalar a b = φ b := by
    change a ⬝ᵥ b = φ b
    rw [← dotProductEquiv_apply_apply]
    simp [a]
  have hz := (Submodule.mem_dualAnnihilator _).mp hφ
  refine ⟨a,⟨?_,?_⟩,rfl⟩
  · intro b hb
    exact (he b).trans (hz _ (Submodule.mem_sup_left hb))
  · intro b hb
    exact (he b).trans (hz _ (Submodule.mem_sup_right hb))

theorem family_size (hM857 : M857) (hM859 : M859) (hM852 : M852) (hM855 : M855)
    {X : V} (hx : smallSeven X) (hp : persistentAt X) (he : (repeatedEdges X).Nonempty)
    (hc : noCutVertex X) (hsmall : (repeatedEdges X).ncard ≤ 10) :
    8 ≤ tangentRank7 X ∧ 2 ≤ finrank ℝ (family X) := by
  have hproj : preservesClasses X (edgeClasses X) := by
    obtain ⟨m,U,Y,f,x,hy,ha,rfl⟩ := hp
    exact (hM852 7 m U Y f hy x ha).1
  have hu := ((hM857 X hx hp).2.2.2 he).2
  have hlo := singleton_bound hM859 hx hc hproj
  have hpart := partition_size X
  have hcl := class_bound X
  have ht := tangent_upper hM855 hx
  have hinj : Function.Injective (ofDual X) :=
    (matrix_inj X).comp (dotProductEquiv ℝ C).symm.injective
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (gramTangent X) (edgeClasses X)
  change _ + tangentRank7 X = _ at hsum
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (gramTangent X ⊔ edgeClasses X)
  have hd' : finrank ℝ (EdgeSpace 7) = 21 := by simp [EdgeSpace,card_edges]
  rw [hd'] at hd
  unfold family
  rw [← (Submodule.equivMapOfInjective (ofDual X) hinj _).finrank_eq]
  omega

theorem family_rank (hM855 : M855) (hM856 : M856)
    {X : V} (hx : smallSeven X) (hp : persistentAt X) (he : (repeatedEdges X).Nonempty)
    (ht : 8 ≤ tangentRank7 X) {M : Op} (hm : M ∈ family X) (hn : M ≠ 0) :
    finrank ℝ M.range = 2 := by
  obtain ⟨a,hs,rfl⟩ := family_mem hm
  apply stress_rank hM855 hM856 hx hp he ht hs
  rintro rfl
  exact hn (map_zero (matrixOf X))

end
end Sphere.Proofs.M860
