import SphereWork.M864.Matching

/-! The zero eigenvalue of a nonempty matching cannot carry the whole
three-dimensional coefficient kernel with zero mass. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

def unmatched (X : Points 7) (t : ℝ) : Finset (Fin 7) := by
  classical
  exact Finset.univ.filter (fun i => ¬∃ j, linked X t i j)

lemma mem_unmatched_iff {X : Points 7} {t : ℝ} {i : Fin 7} :
    i∈unmatched X t ↔ ¬∃ j,linked X t i j := by
  classical
  simp [unmatched]

lemma unmatched_card_le_five {X : Points 7} {t : ℝ} (e : EdgesAt X t) :
    (unmatched X t).card≤5 := by
  classical
  let i := leftEdge e
  let j := rightEdge e
  have hij : i≠j := (left_lt_right e).ne
  have hi : i∉unmatched X t := fun h => (mem_unmatched_iff.mp h) ⟨j,edge_linked e⟩
  have hj : j∉unmatched X t := fun h => (mem_unmatched_iff.mp h) ⟨i,linked_symm (edge_linked e)⟩
  have hsub : unmatched X t ⊆ (Finset.univ.erase i).erase j := by
    intro k hk
    refine Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hk),?_⟩
    exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hk),Finset.mem_univ _⟩
  have hmem : j ∈ (Finset.univ : Finset (Fin 7)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hc : ((Finset.univ.erase i).erase j).card=5 := by
    rw [Finset.card_erase_of_mem hmem,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans_eq hc

def restrictCoords (W : Submodule ℝ (Vec 7)) (S : Finset (Fin 7)) :
    W →ₗ[ℝ] (S → ℝ) where
  toFun z i := z.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_injective_of_supported {W : Submodule ℝ (Vec 7)} {S : Finset (Fin 7)}
    (hs : ∀ (z : W) i,i∉S → z.val i=0) :
    Function.Injective (restrictCoords W S) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  have h := LinearMap.mem_ker.mp hz
  apply Subtype.ext
  funext i
  by_cases hi : i∈S
  · exact congrFun h ⟨i,hi⟩
  · exact hs z i hi

private lemma restrict_erase_injective {X : Points 7} {S : Finset (Fin 7)}
    (i : S) (hs : ∀ z : kernelZeroSum X,∀ j,j∉S → z.val j=0) :
    Function.Injective (restrictCoords (kernelZeroSum X) (S.erase i.val)) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  have h := LinearMap.mem_ker.mp hz
  have ho (j : Fin 7) (hj : j≠i.val) : z.val j=0 := by
    by_cases hj' : j∈S
    · exact congrFun h ⟨j,Finset.mem_erase.mpr ⟨hj,hj'⟩⟩
    · exact hs z j hj'
  have hm : coeffSum z.val=0 := z.property.2
  have he : coeffSum z.val = z.val i.val := by
    change (∑ j, z.val j)=z.val i.val
    exact Finset.sum_eq_single_of_mem i.val (Finset.mem_univ _) (fun j _ hj => ho j hj)
  apply Subtype.ext
  funext j
  by_cases hj : j=i.val
  · rw [hj,←he,hm]
    rfl
  · exact ho j hj

private lemma finrank_support_small (X : Points 7) (S : Finset (Fin 7)) (hS : S.card≤3)
    (hs : ∀ z : kernelZeroSum X,∀ j,j∉S → z.val j=0) :
    Module.finrank ℝ (kernelZeroSum X)≤2 := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨i,hi⟩ := he
    let F := restrictCoords (kernelZeroSum X) (S.erase i)
    have hin : Function.Injective F := restrict_erase_injective ⟨i,hi⟩ hs
    have h := LinearMap.finrank_range_of_inj hin
    have hh := Submodule.finrank_mono (show F.range≤⊤ from le_top)
    rw [h,finrank_top,Module.finrank_pi_fintype] at hh
    simp only [Module.finrank_self,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,Finset.card_univ,Fintype.card_coe,
      Finset.card_erase_of_mem hi] at hh
    omega
  · let F := restrictCoords (kernelZeroSum X) S
    have hin : Function.Injective F := restrict_injective_of_supported hs
    have h := LinearMap.finrank_range_of_inj hin
    have hh := Submodule.finrank_mono (show F.range≤⊤ from le_top)
    have h0 : S=∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [h,finrank_top,Module.finrank_pi_fintype] at hh
    simp only [Module.finrank_self,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,Finset.card_univ,Fintype.card_coe,
      h0,Finset.card_empty] at hh
    omega

def supportVertex (X : Points 7) (S : Finset (Fin 7)) : (S → ℝ) →ₗ[ℝ] E :=
  Fintype.linearCombination ℝ (fun i:S => X i.val)

private lemma supportVertex_surj (hM855 : M855) {X : Points 7}
    (hX : smallSeven X) (S : Finset (Fin 7)) (hS : 4≤S.card) :
    Function.Surjective (supportVertex X S) := by
  let i : Fin 4 → S := fun a => (S.equivFinOfCardEq rfl).symm (Fin.castLE hS a)
  have hi : Function.Injective (fun j : Fin 4 => (i j).val) :=
    Subtype.val_injective.comp ((S.equivFinOfCardEq rfl).symm.injective.comp
      (Fin.castLE_injective hS))
  have h := (hM855 X hX).2.1 (fun j : Fin 4 => (i j).val) hi
  unfold FullRank at h
  apply LinearMap.range_eq_top.mp
  change (Fintype.linearCombination ℝ (fun j:S => X j.val)).range=⊤
  rw [Fintype.range_linearCombination]
  apply top_unique
  rw [←h]
  exact Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨i j,rfl⟩)

private lemma supportVertex_restrict {X : Points 7} {S : Finset (Fin 7)}
    (z : Vec 7) (hz : ∀ i∉S,z i=0) :
    supportVertex X S (fun i:S => z i.val)=vertexMap X z := by
  rw [vertexMap_apply]
  change (∑ i:S, z i.val • X i.val) = _
  rw [Finset.sum_coe_sort (s:=S) (f:=fun i => z i • X i)]
  exact Finset.sum_subset (Finset.subset_univ S) (fun i _ h => by simp [hz i h])

private lemma finrank_support_large (hM855 : M855) {X : Points 7} (hX : smallSeven X)
    (S : Finset (Fin 7)) (hS : 4≤S.card) (hS5 : S.card≤5)
    (hs : ∀ z : kernelZeroSum X,∀ j,j∉S → z.val j=0) :
    Module.finrank ℝ (kernelZeroSum X)≤2 := by
  let F : kernelZeroSum X →ₗ[ℝ] (S → ℝ) := restrictCoords (kernelZeroSum X) S
  have hin : Function.Injective F := restrict_injective_of_supported hs
  have hle : F.range ≤ (supportVertex X S).ker := by
    rintro _ ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    change supportVertex X S (fun i : S => z.val i.val)=0
    rw [supportVertex_restrict z.val (hs z)]
    exact z.property.1
  have hr := LinearMap.finrank_range_add_finrank_ker (supportVertex X S)
  rw [LinearMap.range_eq_top.mpr (supportVertex_surj hM855 hX S hS),finrank_top,
    finrank_euclideanSpace_fin,Module.finrank_pi_fintype] at hr
  simp only [Module.finrank_self,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,Finset.card_univ,Fintype.card_coe] at hr
  have hh := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hin] at hh
  omega

lemma matching_scalar_ne_zero (hM634 : M634) (hM855 : M855)
    {X : Points 7} (hX : smallSeven X) {t : ℝ} (ht : t < -391/500)
    (e : EdgesAt X t) (hdim : Module.finrank ℝ (kernelZeroSum X)=3)
    (hs : ∀ z∈kernelZeroSum X, edgeAction (extremeIndicator X t) z=0) : False := by
  classical
  let S := unmatched X t
  have hS5 : S.card≤5 := unmatched_card_le_five e
  have hsupport (z : kernelZeroSum X) (i : Fin 7) (hi : i∉S) : z.val i=0 := by
    have h : ∃ j, linked X t i j := by
      by_contra! hn
      exact hi (mem_unmatched_iff.mpr (by push_neg; exact hn))
    obtain ⟨j,hij⟩ := h
    have he := congrFun (hs z.val z.property) j
    change edgeAction (extremeIndicator X t) z.val j=0 at he
    rwa [indicatorAction_of_neighbor hM634 hX ht (linked_symm hij)] at he
  have h2 : Module.finrank ℝ (kernelZeroSum X)≤2 := by
    by_cases hc : S.card≤3
    · exact finrank_support_small X S hc hsupport
    · exact finrank_support_large hM855 hX S (by omega) hS5 hsupport
  omega

lemma matching_no_scalar (hM634 : M634) (hM855 : M855) (hM633 : M633)
    {X : Points 7} (hX : smallSeven X) (hdim : Module.finrank ℝ (kernelZeroSum X)=3)
    (hs : ∀ a∈edgeClasses X,∃ c : ℝ,∀ z∈kernelZeroSum X,edgeAction a z=c • z) :
    False := by
  obtain ⟨i,j,hij,ht⟩ := hM633 X hX.1 hX.2.1
  let t := ⟪X i,X j⟫
  have e : EdgesAt X t := ⟨⟨(i,j),hij⟩,rfl⟩
  obtain ⟨c,hc⟩ := hs (extremeIndicator X t) (extremeIndicator_grouped X t)
  by_cases h : c=0
  · exact matching_scalar_ne_zero hM634 hM855 hX ht e hdim
      (fun z hz => by rw [hc z hz,h,zero_smul])
  · exact matching_scalar_ne_nonzero hM634 hX ht e hdim h hc

end Sphere.Proofs.M864Work
