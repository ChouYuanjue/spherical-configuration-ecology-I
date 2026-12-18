/- Stabilizers under a change of frame, via their permutation actions.
   Adapted from SphereProofs/M501.lean by @ChouYuanjue (PR #726),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M506.Slice
import Mathlib.Data.Set.Finite.List

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X : Points n}

private lemma perm {Y : Points n} (c : Configuration Y) (Q : O) :
    Preserves Y Q ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, Y (σ i) = Q (Y i) := by
  constructor
  · intro h
    have ex (i) : ∃ j, Y j = Q (Y i) := by
      change Q (Y i) ∈ Set.range Y
      rw [← h]
      exact ⟨Y i,⟨i,rfl⟩,rfl⟩
    choose σ hσ using ex
    have inj : Function.Injective σ := by
      intro i j e
      exact c.1 (Q.injective (by rw [← hσ,e,hσ]))
    exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨inj,rfl⟩),hσ⟩
  · rintro ⟨σ,hσ⟩
    ext y
    constructor
    · rintro ⟨x,⟨j,rfl⟩,rfl⟩
      exact ⟨σ j,hσ j⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact ⟨_,⟨j,rfl⟩,(hσ j).symm⟩

private lemma group_eq {Y : Points n} (cx : Configuration X) (cy : Configuration Y)
    (hg : FullGroup X = FullGroup Y) (R : O) :
    FullGroup (fun i => R (X i)) = FullGroup (fun i => R (Y i)) := by
  have conj (Z : Points n) (c : Configuration Z) (Q : O) :
      Preserves (fun i => R (Z i)) Q ↔ Preserves Z (R.trans (Q.trans R.symm)) := by
    have conf : Configuration (fun i => R (Z i)) :=
      ⟨R.injective.comp c.1,fun i => (R.norm_map _).trans (c.2 _)⟩
    rw [perm conf,perm c]
    exact exists_congr fun σ => forall_congr' fun i => R.eq_symm_apply.symm
  ext g
  simp only [FullGroup,Set.mem_ofPred_eq]
  refine and_congr_right ?_
  rintro ⟨Q,rfl⟩
  rw [conj _ cx,conj _ cy]
  let U := R.trans (Q.trans R.symm)
  have e (Z : Points n) : Preserves Z U ↔ (U : E → E) ∈ FullGroup Z :=
    ⟨fun h => ⟨⟨U,rfl⟩,h⟩,fun h => h.2⟩
  exact (e X).trans (by rw [hg]; exact (e Y).symm)

/-- Every ordering of orbit sizes is the image of a list of distinct
representative indices. There are only finitely many such lists. -/
private lemma finite_sizes (X : Points n) :
    {L | OrbitSizes X (FullGroup X) L}.Finite := by
  let size (i : Fin n) := (orbit (FullGroup X) (X i)).ncard
  refine ((List.finite_length_le (Fin n) n).image (List.map size)).subset ?_
  rintro L ⟨p,hp,hcov⟩
  choose a ha using (show ∀ i, ∃ j, X j = p i from fun i => (hp i).1)
  have hi : Function.Injective a := by
    have idmem : (id : E → E) ∈ FullGroup X :=
      ⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩,by simp [Preserves]⟩
    intro i j hij
    have eq : p j = p i := by rw [← ha j,← ha i,hij]
    exact (hcov (p i) (hp i).1).unique ⟨id,idmem,rfl⟩ ⟨id,idmem,eq⟩
  refine ⟨List.ofFn a,?_,?_⟩
  · simpa using Fintype.card_le_of_injective a hi
  · rw [List.map_ofFn]
    have e : size ∘ a = L.get := by
      funext i
      simp only [Function.comp_apply,size,ha]
      exact (hp i).2
    rw [e,List.ofFn_get]

/-- M501 can be invoked in the original frame. Intersect the finitely many
radii before quantifying over arbitrary target frames. -/
lemma type_near (h501 : M501) (hc : Configuration X) (hr : FullRank X) :
    ∀ᶠ v : sectionSpace X in 𝓝 0, fixedSlice X v.val →
      ∀ G L, HasType X G L → HasType (sliceMap X v) G L := by
  let S := {L | OrbitSizes X (FullGroup X) L}
  let : Finite S := (finite_sizes X).to_subtype
  have h : ∀ᶠ v : sectionSpace X in 𝓝 0, ∀ L : S, fixedSlice X v.val →
      Configuration (sliceMap X v) ∧ HasType (sliceMap X v) (FullGroup X) L.val := by
    rw [eventually_all]
    intro L
    have htype : HasType X (FullGroup X) L.val :=
      ⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩,L.property⟩
    obtain ⟨r,_,hr',_,forward,_⟩ := h501 n X _ _ hc hr htype
    filter_upwards [ball_mem_nhds (0 : sectionSpace X) hr'] with v hv hfix
    rw [mem_ball,dist_zero_right] at hv
    exact forward v.val hfix hv
  filter_upwards [h] with v hv hfix G L ht
  obtain ⟨⟨R,hR⟩,hL⟩ := ht
  obtain ⟨c,⟨Q,hQ⟩,s⟩ := hv ⟨L,hL⟩ hfix
  have cy : Configuration (fun i => Q (sliceMap X v i)) :=
    ⟨Q.injective.comp c.1,fun i => (Q.norm_map _).trans (c.2 i)⟩
  exact ⟨⟨Q.trans R,(group_eq cy hc hQ R).trans hR⟩,s⟩

end Sphere.Proofs.M506Work
