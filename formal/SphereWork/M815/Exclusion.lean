import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import SphereTasks.Part8AB
import SphereWork.M815.Glue
import SphereWork.M815.Gram
import SphereWork.M815.ArcSym

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

/-! ## Orthogonal witnesses for the two standard reflections -/

/-- Orthogonal reflection in the hyperplane orthogonal to `u`. -/
def reflO (u : E) : O := ((ℝ ∙ u)ᗮ).reflection

lemma coe_reflO {u : E} (hu : ‖u‖ = 1) : (reflO u : E → E) = reflection u := by
  funext x
  rw [reflO, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
  simp only [reflection]
  norm_num
  rw [← smul_smul, real_inner_comm]
  module

lemma flipY_eq_reflection : flipY = reflection (xyz 0 1 0) := by
  funext x
  ext k
  fin_cases k <;>
    simp [flipY, reflection, xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply] <;>
      ring

lemma norm_xyz010 : ‖(xyz 0 1 0 : E)‖ = 1 := by
  have h : ‖(xyz 0 1 0 : E)‖ ^ 2 = 1 := by
    rw [norm_sq_coord]; simp [xyz]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

section StandardGroup

/-- The standard mirror design at arc parameter zero. -/
def glueP0 : Points 7 := designArc 0

lemma glue_arcRemapPerm_invol : ∀ i, arcRemapPerm (arcRemapPerm i) = i := by decide

lemma flipY_designArc_zero (i : Fin 7) :
    flipY (designArc 0 i) = designArc 0 (arcRemapPerm i) := by
  have h := arc_symm 0 (arcRemapPerm i)
  rw [glue_arcRemapPerm_invol] at h
  exact h.symm

lemma preserves_P0_refl : Preserves glueP0 (reflection mirrorNormal) := by
  unfold Preserves
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨stdPair i, by rw [glueP0, glue_refl_designArc]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨glueP0 (stdPair i), ⟨stdPair i, rfl⟩, ?_⟩
    rw [glueP0, glue_refl_designArc, stdPair_invol]

lemma preserves_P0_flipY : Preserves glueP0 flipY := by
  unfold Preserves
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨arcRemapPerm i, by rw [glueP0, flipY_designArc_zero]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨glueP0 (arcRemapPerm i), ⟨arcRemapPerm i, rfl⟩, ?_⟩
    rw [glueP0, flipY_designArc_zero, glue_arcRemapPerm_invol]

/-- Orthogonal witness for the standard `z → -z` reflection. -/
def U3 : O := reflO mirrorNormal

/-- Orthogonal witness for `y → -y`. -/
def U2 : O := reflO (xyz 0 1 0)

lemma coe_U3 : (U3 : E → E) = reflection mirrorNormal :=
  coe_reflO glue_mirrorNormal_norm

lemma coe_U2 : (U2 : E → E) = flipY := by
  rw [U2, coe_reflO norm_xyz010, flipY_eq_reflection]

lemma fullGroup_id_mem (X : Points 7) :
    (id : E → E) ∈ FullGroup X := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E, rfl⟩, ?_⟩
  unfold Preserves
  simp

lemma fullGroup_comp_mem {X : Points 7} {g h : E → E}
    (hg : g ∈ FullGroup X) (hh : h ∈ FullGroup X) : g ∘ h ∈ FullGroup X := by
  obtain ⟨⟨U, rfl⟩, hpresU⟩ := hg
  obtain ⟨⟨V, rfl⟩, hpresV⟩ := hh
  refine ⟨⟨V.trans U, ?_⟩, ?_⟩
  · ext x
    rfl
  · unfold Preserves at hpresU hpresV ⊢
    change (⇑U ∘ ⇑V) '' Set.range X = Set.range X
    rw [Set.image_comp, hpresV, hpresU]

lemma U3_mem_FullGroup : (U3 : E → E) ∈ FullGroup glueP0 := by
  refine ⟨⟨U3, rfl⟩, ?_⟩
  rw [coe_U3]
  exact preserves_P0_refl

lemma U2_mem_FullGroup : (U2 : E → E) ∈ FullGroup glueP0 := by
  refine ⟨⟨U2, rfl⟩, ?_⟩
  rw [coe_U2]
  exact preserves_P0_flipY

/-- The four explicit symmetries of `glueP0`. -/
def E4 : Set (E → E) :=
  {id, (U3 : E → E), (U2 : E → E), ⇑(U3.trans U2)}

lemma E4_subset_FullGroup : E4 ⊆ FullGroup glueP0 := by
  intro g hg
  simp only [E4, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact fullGroup_id_mem glueP0
  · exact U3_mem_FullGroup
  · exact U2_mem_FullGroup
  · have h := fullGroup_comp_mem U2_mem_FullGroup U3_mem_FullGroup
    convert h using 1
    ext x
    rfl

lemma ncard_fullGroup_orth (X : Points 7) (Q0 : O) :
    (FullGroup (fun i => Q0 (X i))).ncard = (FullGroup X).ncard := by
  have himg : FullGroup (fun i => Q0 (X i)) =
      (fun h : E → E => fun x => Q0 (h (Q0.symm x))) '' (FullGroup X) := by
    ext g
    rw [glue_fullGroup_orth]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
  rw [himg, Set.ncard_image_of_injective]
  intro h1 h2 hEq
  funext x
  have h := congrFun hEq (Q0 x)
  simpa using h

end StandardGroup

section C2vCard

def gave2 : E → E := fun x => xyz (-x 0) (-x 1) (x 2)
def gave3 : E → E := fun x => xyz (-x 0) (x 1) (x 2)

lemma C2v_eq :
    C2v = ({id, flipY, gave2, gave3} : Set (E → E)) := by
  ext g
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    fin_cases j
    · rcases hs with rfl | rfl
      · left
        funext x; ext k; fin_cases k <;> simp [turn, xyz]
      · right; left
        funext x; ext k; fin_cases k <;> simp [turn, flipY, xyz]
    · rcases hs with rfl | rfl
      · right; right; left
        funext x; ext k; fin_cases k <;>
          simp [turn, gave2, xyz, Real.cos_pi, Real.sin_pi] <;> ring
      · right; right; right
        funext x; ext k; fin_cases k <;>
          simp [turn, gave3, xyz, Real.cos_pi, Real.sin_pi] <;> ring
  · intro hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨0, 1, Or.inl rfl, by funext x; ext k; fin_cases k <;> simp [turn, xyz]⟩
    · exact ⟨0, -1, Or.inr rfl, by funext x; ext k; fin_cases k <;>
        simp [turn, flipY, xyz]⟩
    · exact ⟨1, 1, Or.inl rfl, by funext x; ext k; fin_cases k <;>
        simp [turn, gave2, xyz, Real.cos_pi, Real.sin_pi] <;> ring⟩
    · exact ⟨1, -1, Or.inr rfl, by funext x; ext k; fin_cases k <;>
        simp [turn, gave3, xyz, Real.cos_pi, Real.sin_pi] <;> ring⟩

lemma distinct_C2v_four :
    (id : E → E) ≠ flipY ∧ (id : E → E) ≠ gave2 ∧
      (id : E → E) ≠ gave3 ∧ flipY ≠ gave2 ∧ flipY ≠ gave3 ∧ gave2 ≠ gave3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h1 := congrFun h (xyz 0 1 0); simp [flipY, xyz] at h1; norm_num at h1
  · intro h; have h1 := congrFun h (xyz 1 0 0); simp [gave2, xyz] at h1; norm_num at h1
  · intro h; have h1 := congrFun h (xyz 1 0 0); simp [gave3, xyz] at h1; norm_num at h1
  · intro h; have h1 := congrFun h (xyz 1 0 0); simp [flipY, gave2, xyz] at h1; norm_num at h1
  · intro h; have h1 := congrFun h (xyz 0 1 0); simp [flipY, gave3, xyz] at h1; norm_num at h1
  · intro h; have h1 := congrFun h (xyz 0 1 0); simp [gave2, gave3, xyz] at h1; norm_num at h1

lemma ncard_C2v : C2v.ncard = 4 := by
  rw [C2v_eq]
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := distinct_C2v_four
  rw [show ({id, flipY, gave2, gave3} : Set (E → E)) =
      insert (id : E → E) (insert flipY (insert gave2 {gave3})) by rfl]
  rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        push Not
        exact ⟨d01, d02, d03⟩)]
  rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        push Not
        exact ⟨d12, d13⟩)]
  rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        push Not
        exact d23)]
  rw [Set.ncard_singleton]

lemma ncard_E4 : E4.ncard = 4 := by
  have hP : Function.Injective glueP0 := (arc_config 0).1
  have e0 : (id : E → E) (glueP0 3) = glueP0 3 := rfl
  have e1 : (U3 : E → E) (glueP0 3) = glueP0 4 := by
    rw [coe_U3, glueP0, glue_refl_designArc, stdPair_three]
  have e2 : (U2 : E → E) (glueP0 3) = glueP0 5 := by
    rw [coe_U2, glueP0, flipY_designArc_zero, arcRemapPerm_three]
  have e3 : (⇑(U3.trans U2)) (glueP0 3) = glueP0 6 := by
    rw [LinearIsometryEquiv.trans_apply, coe_U2, coe_U3, glueP0]
    rw [glue_refl_designArc, stdPair_three]
    rw [flipY_designArc_zero, arcRemapPerm_four]
  have dist : ∀ (i j : Fin 7), i ≠ j → glueP0 i ≠ glueP0 j := fun i j hij h => hij (hP h)
  have d01' : (id : E → E) ≠ (U3 : E → E) := by
    intro h; apply dist 3 4 (by decide)
    rw [← e0, ← e1, h]
  have d02' : (id : E → E) ≠ (U2 : E → E) := by
    intro h; apply dist 3 5 (by decide)
    rw [← e0, ← e2, h]
  have d03' : (id : E → E) ≠ (⇑(U3.trans U2)) := by
    intro h; apply dist 3 6 (by decide)
    rw [← e0, ← e3, h]
  have d12' : (U3 : E → E) ≠ (U2 : E → E) := by
    intro h; apply dist 4 5 (by decide)
    rw [← e1, ← e2, h]
  have d13' : (U3 : E → E) ≠ (⇑(U3.trans U2)) := by
    intro h; apply dist 4 6 (by decide)
    rw [← e1, ← e3, h]
  have d23' : (U2 : E → E) ≠ (⇑(U3.trans U2)) := by
    intro h; apply dist 5 6 (by decide)
    rw [← e2, ← e3, h]
  unfold E4
  rw [show ({(id : E → E), (U3 : E → E), (U2 : E → E), ⇑(U3.trans U2)} : Set (E → E)) =
      insert (id : E → E) (insert (U3 : E → E) (insert (U2 : E → E) {⇑(U3.trans U2)})) by rfl]
  rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; push Not
        exact ⟨d01', d02', d03'⟩)]
  rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; push Not
        exact ⟨d12', d13'⟩)]
  rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; push Not
        exact d23')]
  rw [Set.ncard_singleton]

end C2vCard

section Exclusion

lemma fullGroup_P0_eq_E4 : FullGroup glueP0 = E4 := by
  obtain ⟨⟨Q0, hQ0⟩, -⟩ := glue_hasType_designArc_zero
  have hFG : (FullGroup glueP0).ncard = 4 := by
    have h := ncard_fullGroup_orth glueP0 Q0
    rw [← h]
    change (FullGroup (fun i => Q0 (designArc 0 i))).ncard = 4
    rw [hQ0]
    exact ncard_C2v
  have hfin : (FullGroup glueP0).Finite :=
    Set.finite_of_ncard_pos (by rw [hFG]; norm_num)
  have hle : (FullGroup glueP0).ncard ≤ E4.ncard := by
    rw [hFG, ncard_E4]
  exact (Set.eq_of_subset_of_ncard_le E4_subset_FullGroup hle hfin).symm

/-- Squared Frobenius difference between the Gram matrix of `X` and its
relabeling by `σ`. -/
def GramDiff (X : Points 7) (σ : Equiv.Perm (Fin 7)) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7, (⟪X (σ i), X (σ j)⟫ - ⟪X i, X j⟫) ^ 2

lemma gramDiff_nonneg (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    0 ≤ GramDiff X σ := by
  unfold GramDiff
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma gramDiff_eq_zero_iff (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    GramDiff X σ = 0 ↔ ∀ i j : Fin 7, ⟪X (σ i), X (σ j)⟫ = ⟪X i, X j⟫ := by
  unfold GramDiff
  constructor
  · intro h i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun i : Fin 7 => ∑ j : Fin 7, (⟪X (σ i), X (σ j)⟫ - ⟪X i, X j⟫) ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun j : Fin 7 => (⟪X (σ i), X (σ j)⟫ - ⟪X i, X j⟫) ^ 2)
      (fun j _ => sq_nonneg _)).mp h1 j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · intro h
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [h i j, sub_self, zero_pow two_ne_zero]

lemma continuous_gramDiff (σ : Equiv.Perm (Fin 7)) :
    Continuous (fun X : Points 7 => GramDiff X σ) := by
  unfold GramDiff
  fun_prop

lemma exists_delta_gramDiff_pos (P : Points 7) (s : Finset (Equiv.Perm (Fin 7)))
    (hs : ∀ σ ∈ s, 0 < GramDiff P σ) :
    ∃ δ > 0, ∀ Y : Points 7, dist Y P < δ → ∀ σ ∈ s, 0 < GramDiff Y σ := by
  have hopen : IsOpen (⋂ σ ∈ s, {Y : Points 7 | 0 < GramDiff Y σ}) := by
    apply isOpen_biInter_finset
    intro σ _
    exact isOpen_lt continuous_const (continuous_gramDiff σ)
  have hmem : P ∈ ⋂ σ ∈ s, {Y : Points 7 | 0 < GramDiff Y σ} := by
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro σ hσ
    exact hs σ hσ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen P hmem
  refine ⟨δ, hδ, fun Y hY σ hσ => ?_⟩
  have h := hball hY
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at h
  exact h σ hσ

/-- Permutations which preserve the Gram matrix of `designArc 0`. -/
def G4perm : Finset (Equiv.Perm (Fin 7)) :=
  {1, stdPair, arcRemapPerm, stdPair * arcRemapPerm}

lemma P0_stdPair (i : Fin 7) :
    designArc 0 (stdPair i) = (U3 : E → E) (designArc 0 i) := by
  rw [coe_U3]
  exact (glue_refl_designArc 0 i).symm

lemma P0_arcRemap (i : Fin 7) :
    designArc 0 (arcRemapPerm i) = (U2 : E → E) (designArc 0 i) := by
  rw [coe_U2]
  exact (flipY_designArc_zero i).symm

lemma U2_U3_comm : (fun x : E => (U2 : E → E) ((U3 : E → E) x)) =
    fun x : E => (U3 : E → E) ((U2 : E → E) x) := by
  funext x
  rw [coe_U2, coe_U3]
  ext k
  fin_cases k <;>
    simp [flipY, reflection, mirrorNormal, xyz, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply]

lemma P0_prod (i : Fin 7) :
    designArc 0 ((stdPair * arcRemapPerm) i) =
      (U3.trans U2 : E → E) (designArc 0 i) := by
  rw [Equiv.Perm.mul_apply, P0_stdPair, P0_arcRemap, LinearIsometryEquiv.trans_apply]
  exact (congrFun U2_U3_comm (designArc 0 i)).symm

lemma gramPresPerm_designArc_zero (σ : Equiv.Perm (Fin 7)) :
    (∀ i j : Fin 7, ⟪designArc 0 (σ i), designArc 0 (σ j)⟫ =
      ⟪designArc 0 i, designArc 0 j⟫) ↔ σ ∈ G4perm := by
  constructor
  · intro hσ
    obtain ⟨Q, hQ⟩ := gram_align (designArc 0) (fun i => designArc 0 (σ i))
      (fun i j => (hσ i j).symm)
    have hQmem : (Q : E → E) ∈ FullGroup glueP0 := by
      refine ⟨⟨Q, rfl⟩, ?_⟩
      unfold Preserves
      ext x; constructor
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
        exact ⟨σ.symm i, by simpa [glueP0] using hQ (σ.symm i)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨designArc 0 (σ i), ⟨σ i, rfl⟩, (hQ i).symm⟩
    rw [fullGroup_P0_eq_E4] at hQmem
    have hP : Function.Injective (designArc 0) := (arc_config 0).1
    simp only [E4, Set.mem_insert_iff, Set.mem_singleton_iff] at hQmem
    rcases hQmem with hQid | hQ3 | hQ2 | hQprod
    · simp only [G4perm, Finset.mem_insert, Finset.mem_singleton]
      left
      apply Equiv.ext
      intro i
      have h' : designArc 0 i = designArc 0 (σ i) := by
        have := hQ i
        rw [hQid] at this
        simpa using this
      have hi := hP h'
      simpa using hi.symm
    · simp only [G4perm, Finset.mem_insert, Finset.mem_singleton]
      right; left
      apply Equiv.ext
      intro i
      have h := hQ i
      rw [hQ3, coe_U3] at h
      rw [glue_refl_designArc 0 (σ i)] at h
      have hi := hP h
      have := congrArg stdPair hi
      simpa [stdPair_invol] using this.symm
    · simp only [G4perm, Finset.mem_insert, Finset.mem_singleton]
      right; right; left
      apply Equiv.ext
      intro i
      have h := hQ i
      rw [hQ2, coe_U2, flipY_designArc_zero (σ i)] at h
      have hi := hP h
      have := congrArg arcRemapPerm hi
      simpa [glue_arcRemapPerm_invol] using this.symm
    · simp only [G4perm, Finset.mem_insert, Finset.mem_singleton]
      right; right; right
      apply Equiv.ext
      intro i
      have h := hQ i
      rw [hQprod] at h
      change designArc 0 i = (U3.trans U2 : E → E) (designArc 0 (σ i)) at h
      rw [← P0_prod (σ i)] at h
      have hi := hP h
      have hpinv : ∀ x : Fin 7, (stdPair * arcRemapPerm) ((stdPair * arcRemapPerm) x) = x := by
        decide
      have hstep : designArc 0 ((stdPair * arcRemapPerm) i) = designArc 0 (σ i) := by
        have hc := congrArg (fun x => designArc 0 ((stdPair * arcRemapPerm) x)) hi
        rwa [hpinv (σ i)] at hc
      have := hP hstep
      simpa using this.symm
  · intro hσ
    simp only [G4perm, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · intro i j; rfl
    · intro i j
      rw [P0_stdPair i, P0_stdPair j]
      exact U3.inner_map_map _ _
    · intro i j
      rw [P0_arcRemap i, P0_arcRemap j]
      exact U2.inner_map_map _ _
    · intro i j
      rw [P0_prod i, P0_prod j]
      exact (U3.trans U2).inner_map_map _ _

lemma gramDiff_P0_pos_of_not_mem {σ : Equiv.Perm (Fin 7)} (hσ : σ ∉ G4perm) :
    0 < GramDiff (designArc 0) σ := by
  have hne : GramDiff (designArc 0) σ ≠ 0 := by
    intro h0
    exact hσ ((gramPresPerm_designArc_zero σ).mp ((gramDiff_eq_zero_iff _ _).mp h0))
  exact lt_of_le_of_ne (gramDiff_nonneg _ _) (Ne.symm hne)

/-- Uniform permutation exclusion near `designArc 0`: for `Y` close to
`designArc 0`, every Gram-preserving relabeling of `Y` lies in `G4perm`. -/
lemma exists_delta_perm_exclusion :
    ∃ δ > 0, ∀ Y : Points 7, dist Y (designArc 0) < δ →
      ∀ σ : Equiv.Perm (Fin 7),
        (∀ i j : Fin 7, ⟪Y (σ i), Y (σ j)⟫ = ⟪Y i, Y j⟫) → σ ∈ G4perm := by
  let s : Finset (Equiv.Perm (Fin 7)) := Finset.univ.filter (fun σ => σ ∉ G4perm)
  have hs : ∀ σ ∈ s, 0 < GramDiff (designArc 0) σ := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    exact gramDiff_P0_pos_of_not_mem hσ.2
  obtain ⟨δ, hδ, hball⟩ := exists_delta_gramDiff_pos (designArc 0) s hs
  refine ⟨δ, hδ, fun Y hY σ hσ => ?_⟩
  by_contra hmem
  have hσs : σ ∈ s := by simp [s, hmem]
  have hpos := hball Y hY σ hσs
  have hzero : GramDiff Y σ = 0 := (gramDiff_eq_zero_iff Y σ).mpr hσ
  linarith

end Exclusion

end Sphere.Work.M815
