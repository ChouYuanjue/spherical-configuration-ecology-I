import SphereWork.M861.Classify

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861

namespace SphereWork.M861

variable {X : Points 7}

lemma swapOp_preserves_NormalStress
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2) {a : EdgeSpace 7}
    (ha : NormalStress X a) :
    NormalStress X (swapOp (X := X) hcard a) := by
  rw [← refl_edgeClasses_eq_swap (X := X) hcard a]
  exact refl_preserves_normal X hpres (by simpa [normalStress, NormalStress] using ha)

lemma swapOp_ne_zero (X : Points 7) (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {a : EdgeSpace 7} (ha : a ≠ 0) :
    swapOp (X := X) hcard a ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun x => swapOp (X := X) hcard x) h
  simpa [swapOp_involutive hcard] using this

lemma supp_swapOp_eq_map (X : Points 7) (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    (a : EdgeSpace 7) :
    supp (swapOp (X := X) hcard a) =
      (supp a).map (edgePerm X hcard).toEmbedding := by
  ext e
  rw [mem_supp, Finset.mem_map]
  simp only [swapOp_apply]
  constructor
  · intro h
    refine ⟨edgePerm X hcard e, ?_, ?_⟩
    · simpa [mem_supp] using h
    · exact edgePerm_involutive hcard e
  · rintro ⟨x, hx, hxe⟩
    have hxne : a x ≠ 0 := by simpa [mem_supp] using hx
    have hx' : x = edgePerm X hcard e := by
      have := congrArg (fun z => edgePerm X hcard z) hxe
      simpa [edgePerm_involutive hcard] using this
    simpa [swapOp_apply, hx'] using hxne

lemma MinimalSupport_swapOp
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2) {a : EdgeSpace 7}
    (hmin : MinimalSupport X a) :
    MinimalSupport X (swapOp (X := X) hcard a) := by
  classical
  refine ⟨swapOp_preserves_NormalStress hpres hcard hmin.1,
    swapOp_ne_zero X hcard hmin.2.1, ?_⟩
  intro b hbN hb0 hsub
  let p := edgePerm X hcard
  have hsub_img : (supp b).map p.toEmbedding ⊂
      (supp (swapOp (X := X) hcard a)).map p.toEmbedding := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.map_subset_map.mpr (le_of_lt hsub), ?_⟩
    intro heq
    have hEq := (Finset.map_injective p.toEmbedding) heq
    exact (ne_of_lt hsub) hEq
  -- rewrite both sides via supp_swapOp_eq_map
  have hleft : supp (swapOp (X := X) hcard b) =
      (supp b).map p.toEmbedding := supp_swapOp_eq_map X hcard b
  have hright : supp (swapOp (X := X) hcard (swapOp (X := X) hcard a)) =
      (supp (swapOp (X := X) hcard a)).map p.toEmbedding :=
    supp_swapOp_eq_map X hcard (swapOp (X := X) hcard a)
  have hright' : supp (swapOp (X := X) hcard (swapOp (X := X) hcard a)) = supp a := by
    simp [swapOp_involutive hcard]
  have hsub_a : supp (swapOp (X := X) hcard b) ⊂ supp a := by
    rw [hleft, ← hright', hright]
    exact hsub_img
  exact hmin.2.2 (swapOp (X := X) hcard b)
    (swapOp_preserves_NormalStress hpres hcard hbN)
    (swapOp_ne_zero X hcard hb0) hsub_a

/-- Minimal-support sets of edges. -/
def MinSupportSet (X : Points 7) (E : Finset (ChordIndex 7)) : Prop :=
  ∃ a : EdgeSpace 7, MinimalSupport X a ∧ supp a = E

lemma MinSupportSet_map_edgePerm
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2) {E : Finset (ChordIndex 7)}
    (hE : MinSupportSet X E) :
    MinSupportSet X (E.map (edgePerm X hcard).toEmbedding) := by
  obtain ⟨a, ha, rfl⟩ := hE
  refine ⟨swapOp (X := X) hcard a, MinimalSupport_swapOp hpres hcard ha, ?_⟩
  exact supp_swapOp_eq_map X hcard a

end SphereWork.M861
