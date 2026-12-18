import SphereTasks.Part8AB
import SphereWork.M815.ArcSym
import SphereWork.M815.V320
import SphereWork.M815.V811.Arc
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# M815: interface glue

This file collects (a) invariance of the penalty, mirror count and `HasType`
under orthogonal maps and relabelings, (b) the canonical type of `designArc 0`,
(c) compactness/subsequence tools, and (d) reductions from sequential
statements to the constant-threshold form required by M815.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

/-! ## Reflection in the standard mirror -/

lemma glue_refl_mirrorNormal_xyz (x y z : ℝ) :
    reflection mirrorNormal (xyz x y z) = xyz x y (-z) := by
  ext i
  fin_cases i <;>
    simp [reflection, mirrorNormal, xyz, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply] <;> ring

lemma glue_refl_designArc (v : ℝ) (i : Fin 7) :
    reflection mirrorNormal (designArc v i) = designArc v (stdPair i) := by
  fin_cases i
  · change reflection mirrorNormal (designArc v 0) = designArc v (stdPair 0)
    rw [stdPair_zero, d0, glue_refl_mirrorNormal_xyz]
    simp
  · change reflection mirrorNormal (designArc v 1) = designArc v (stdPair 1)
    rw [stdPair_one, d1, d2, glue_refl_mirrorNormal_xyz]
  · change reflection mirrorNormal (designArc v 2) = designArc v (stdPair 2)
    rw [stdPair_two, d2, d1, glue_refl_mirrorNormal_xyz]
    simp
  · change reflection mirrorNormal (designArc v 3) = designArc v (stdPair 3)
    rw [stdPair_three, d3, d4, glue_refl_mirrorNormal_xyz]
  · change reflection mirrorNormal (designArc v 4) = designArc v (stdPair 4)
    rw [stdPair_four, d4, d3, glue_refl_mirrorNormal_xyz]
    simp
  · change reflection mirrorNormal (designArc v 5) = designArc v (stdPair 5)
    rw [stdPair_five, d5, d6, glue_refl_mirrorNormal_xyz]
  · change reflection mirrorNormal (designArc v 6) = designArc v (stdPair 6)
    rw [stdPair_six, d6, d5, glue_refl_mirrorNormal_xyz]
    simp

lemma glue_mirrorNormal_norm : ‖mirrorNormal‖ = 1 := by
  have h2 : ‖mirrorNormal‖ ^ 2 = 1 := by
    rw [norm_sq_coord]
    simp [mirrorNormal, xyz]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h2)

lemma glue_designArc_mirrorCount (v : ℝ) : mirrorCount (designArc v) 1 := by
  refine ⟨mirrorNormal, ⟨glue_mirrorNormal_norm, ?_⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨stdPair i, by rw [glue_refl_designArc]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨designArc v (stdPair i), ⟨stdPair i, rfl⟩, ?_⟩
      rw [glue_refl_designArc, stdPair_invol]
  · have hcfg := arc_config v
    have hfixset : fixed (designArc v) mirrorNormal =
        designArc v '' {i : Fin 7 | stdPair i = i} := by
      ext x
      constructor
      · rintro ⟨⟨i, rfl⟩, hx⟩
        refine ⟨i, ?_, rfl⟩
        apply hcfg.1
        rw [glue_refl_designArc] at hx
        exact hx
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        rw [glue_refl_designArc, hi]
    have hset : {i : Fin 7 | stdPair i = i} = {0} := by
      ext i
      fin_cases i <;> simp [stdPair_zero, stdPair_one, stdPair_two, stdPair_three,
        stdPair_four, stdPair_five, stdPair_six]
    rw [hfixset, Set.ncard_image_of_injective _ hcfg.1, hset, Set.ncard_singleton]

/-! ## Invariance of `HasType` under orthogonal maps and relabeling -/

lemma glue_range_orth (X : Points 7) (Q0 : O) :
    Set.range (fun i => Q0 (X i)) = Q0 '' Set.range X := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

lemma glue_range_perm (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    Set.range (fun i => X (σ i)) = Set.range X := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩

lemma glue_preserves_orth_of (X : Points 7) (Q0 U : O) (h : Preserves X U) :
    Preserves (fun i => Q0 (X i)) (fun x => Q0 (U (Q0.symm x))) := by
  unfold Preserves at h ⊢
  rw [glue_range_orth]
  have h1 : (fun x => Q0 (U (Q0.symm x))) '' (Q0 '' Set.range X) =
      (fun x => Q0 (U x)) '' Set.range X := by
    rw [Set.image_image]
    have hc : (fun x => Q0 (U (Q0.symm (Q0 x)))) = fun x => Q0 (U x) := by
      funext x; simp
    rw [hc]
  rw [h1, ← Set.image_image, h]

lemma glue_preserves_orth_symm (X : Points 7) (Q0 U : O)
    (h : Preserves (fun i => Q0 (X i)) U) :
    Preserves X (fun x => Q0.symm (U (Q0 x))) := by
  unfold Preserves at h ⊢
  rw [glue_range_orth] at h
  have h1 : Q0.symm '' (U '' (Q0 '' Set.range X)) =
      (fun x => Q0.symm (U (Q0 x))) '' Set.range X := by
    rw [Set.image_image, Set.image_image]
  rw [← h1, h, Set.image_image]
  ext x; simp

/-- Conjugation `Q0.symm ∘ U ∘ Q0`. -/
def glue_conjO (Q0 U : O) : O := Q0.trans (U.trans Q0.symm)

lemma glue_coe_conjO (Q0 U : O) :
    (glue_conjO Q0 U : E → E) = fun x => Q0.symm (U (Q0 x)) := by
  ext x; rfl

/-- Conjugation `Q0 ∘ U ∘ Q0.symm`. -/
def glue_conjO' (Q0 U : O) : O := Q0.symm.trans (U.trans Q0)

lemma glue_coe_conjO' (Q0 U : O) :
    (glue_conjO' Q0 U : E → E) = fun x => Q0 (U (Q0.symm x)) := by
  ext x; rfl

lemma glue_fullGroup_orth (X : Points 7) (Q0 : O) :
    FullGroup (fun i => Q0 (X i)) =
      {g | ∃ h ∈ FullGroup X, g = fun x => Q0 (h (Q0.symm x))} := by
  ext g
  constructor
  · rintro ⟨⟨U, rfl⟩, hpres⟩
    refine ⟨fun x => Q0.symm (U (Q0 x)), ?_, ?_⟩
    · refine ⟨⟨glue_conjO Q0 U, ?_⟩, ?_⟩
      · rw [glue_coe_conjO]
      · exact glue_preserves_orth_symm X Q0 U hpres
    · ext x; simp
  · rintro ⟨h, ⟨⟨U, hU⟩, hpres⟩, rfl⟩
    have hpresU : Preserves X (U : E → E) := by simpa [hU] using hpres
    refine ⟨⟨glue_conjO' Q0 U, ?_⟩, ?_⟩
    · rw [glue_coe_conjO']
      funext x
      exact congrArg Q0 (congrFun hU (Q0.symm x))
    · simpa only [glue_coe_conjO', ← hU] using glue_preserves_orth_of X Q0 U hpresU

lemma glue_orbit_orth_iff (X : Points 7) (Q0 : O) (p q : E) :
    q ∈ orbit (FullGroup X) p ↔
      Q0 q ∈ orbit (FullGroup (fun i => Q0 (X i))) (Q0 p) := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨fun x => Q0 (h (Q0.symm x)), ?_, ?_⟩
    · rw [glue_fullGroup_orth]
      exact ⟨h, hh, rfl⟩
    · simp
  · rintro ⟨g, hg, hgq⟩
    rw [glue_fullGroup_orth] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    refine ⟨h, hh, ?_⟩
    have := congrArg Q0.symm hgq
    simpa using this

lemma glue_orbit_orth (X : Points 7) (Q0 : O) (p : E) :
    orbit (FullGroup (fun i => Q0 (X i))) (Q0 p) =
      Q0 '' orbit (FullGroup X) p := by
  ext z; constructor
  · rintro hz
    refine ⟨Q0.symm z, ?_, by simp⟩
    exact (glue_orbit_orth_iff X Q0 p (Q0.symm z)).mpr (by simpa using hz)
  · rintro ⟨q, hq, rfl⟩
    exact (glue_orbit_orth_iff X Q0 p q).mp hq

lemma glue_orbitSizes_orth_iff (X : Points 7) (Q0 : O) (L : List ℕ) :
    OrbitSizes X (FullGroup X) L ↔
      OrbitSizes (fun i => Q0 (X i)) (FullGroup (fun i => Q0 (X i))) L := by
  unfold OrbitSizes
  constructor
  · rintro ⟨p, hp, hcov⟩
    refine ⟨fun i => Q0 (p i), ?_, ?_⟩
    · intro i
      obtain ⟨hx, hcard⟩ := hp i
      obtain ⟨j, hj⟩ := hx
      refine ⟨⟨j, by simp [hj]⟩, ?_⟩
      rw [glue_orbit_orth X Q0 (p i), Set.ncard_image_of_injective _ Q0.injective]
      exact hcard
    · intro x hx
      rw [glue_range_orth] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨i, hi, huniq⟩ := hcov y hy
      refine ⟨i, ?_, ?_⟩
      · exact (glue_orbit_orth_iff X Q0 (p i) y).mp hi
      · intro j hj
        apply huniq
        exact (glue_orbit_orth_iff X Q0 (p j) y).mpr hj
  · rintro ⟨p, hp, hcov⟩
    refine ⟨fun i => Q0.symm (p i), ?_, ?_⟩
    · intro i
      obtain ⟨hx, hcard⟩ := hp i
      rw [glue_range_orth] at hx
      obtain ⟨y, hy, hyeq⟩ := hx
      have hmem : Q0.symm (p i) ∈ Set.range X := by
        rw [← hyeq]; simpa using hy
      refine ⟨hmem, ?_⟩
      have h2 : orbit (FullGroup (fun i => Q0 (X i))) (p i) =
          Q0 '' orbit (FullGroup X) (Q0.symm (p i)) := by
        have := glue_orbit_orth X Q0 (Q0.symm (p i))
        simpa using this
      have ho : orbit (FullGroup X) (Q0.symm (p i)) =
          Q0.symm '' orbit (FullGroup (fun i => Q0 (X i))) (p i) := by
        rw [h2, Set.image_image]
        ext z; simp
      rw [ho, Set.ncard_image_of_injective _ Q0.symm.injective]
      exact hcard
    · intro x hx
      obtain ⟨j, rfl⟩ := hx
      have hQx : Q0 (X j) ∈ Set.range (fun i => Q0 (X i)) := ⟨j, rfl⟩
      obtain ⟨i, hi, huniq⟩ := hcov (Q0 (X j)) hQx
      refine ⟨i, ?_, ?_⟩
      · exact (glue_orbit_orth_iff X Q0 (Q0.symm (p i)) (X j)).mpr (by simpa using hi)
      · intro j' hj'
        exact huniq j' (by simpa using (glue_orbit_orth_iff X Q0 (Q0.symm (p j')) (X j)).mp hj')

lemma glue_fullGroup_comp_perm_orth (X : Points 7) (σ : Equiv.Perm (Fin 7)) (Q0 : O) :
    FullGroup (fun i => Q0 (X (σ i))) = FullGroup (fun i => Q0 (X i)) := by
  unfold FullGroup Preserves
  have hr : Set.range (fun i => Q0 (X (σ i))) = Set.range (fun i => Q0 (X i)) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩
  rw [hr]

lemma glue_hasType_orth_iff (X : Points 7) (Q0 : O) (G : Set (E → E)) (L : List ℕ) :
    HasType X G L ↔ HasType (fun i => Q0 (X i)) G L := by
  unfold HasType
  constructor
  · rintro ⟨⟨Q, hQ⟩, horb⟩
    refine ⟨⟨Q0.symm.trans Q, ?_⟩, (glue_orbitSizes_orth_iff X Q0 L).mp horb⟩
    have hfun : (fun i => (Q0.symm.trans Q) (Q0 (X i))) = fun i => Q (X i) := by
      funext i; simp
    rw [hfun]
    exact hQ
  · rintro ⟨⟨Q, hQ⟩, horb⟩
    refine ⟨⟨Q0.trans Q, ?_⟩, (glue_orbitSizes_orth_iff X Q0 L).mpr horb⟩
    have hfun : (fun i => (Q0.trans Q) (X i)) = fun i => Q (Q0 (X i)) := by
      funext i; rfl
    rw [hfun]
    exact hQ

lemma glue_fullGroup_perm (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    FullGroup (fun i => X (σ i)) = FullGroup X := by
  unfold FullGroup Preserves
  rw [glue_range_perm]

lemma glue_hasType_perm_iff (X : Points 7) (σ : Equiv.Perm (Fin 7)) (G : Set (E → E)) (L : List ℕ) :
    HasType X G L ↔ HasType (fun i => X (σ i)) G L := by
  unfold HasType
  simp only [glue_fullGroup_perm X σ]
  have h1 : (∃ Q : O, FullGroup (fun i => Q (X (σ i))) = G) ↔
      (∃ Q : O, FullGroup (fun i => Q (X i)) = G) := by
    constructor
    · rintro ⟨Q, hQ⟩; exact ⟨Q, by rwa [← glue_fullGroup_comp_perm_orth X σ Q]⟩
    · rintro ⟨Q, hQ⟩; exact ⟨Q, by rwa [glue_fullGroup_comp_perm_orth X σ Q]⟩
  have h2 : OrbitSizes X (FullGroup X) L ↔
      OrbitSizes (fun i => X (σ i)) (FullGroup X) L := by
    unfold OrbitSizes
    simp only [glue_fullGroup_perm X σ, glue_range_perm]
  rw [h1]
  exact and_congr_right (fun _ => h2)


/-! ## Reflection, mirror count and configuration under orthogonal maps -/

lemma glue_reflection_orth (Q : O) (u x : E) :
    reflection (Q u) (Q x) = Q (reflection u x) := by
  unfold reflection
  simp [map_sub, map_smul, Q.inner_map_map]

lemma glue_fixed_orth (X : Points 7) (Q : O) (u : E) :
    fixed (fun i => Q (X i)) (Q u) = Q '' fixed X u := by
  ext y
  constructor
  · rintro ⟨⟨i, rfl⟩, hy⟩
    refine ⟨X i, ⟨⟨i, rfl⟩, ?_⟩, rfl⟩
    have h := congrArg Q.symm hy
    simpa [glue_reflection_orth] using h
  · rintro ⟨x, ⟨⟨i, rfl⟩, hx⟩, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    rw [glue_reflection_orth, hx]

lemma glue_preserves_orth_iff (X : Points 7) (Q : O) (u : E) :
    Preserves (fun i => Q (X i)) (reflection (Q u)) ↔ Preserves X (reflection u) := by
  unfold Preserves
  rw [glue_range_orth]
  have himg : Q '' (reflection u '' Set.range X) =
      reflection (Q u) '' (Q '' Set.range X) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    funext x
    exact (glue_reflection_orth Q u x).symm
  rw [← himg]
  constructor
  · intro h
    ext y
    constructor
    · intro hy
      have hy' : Q y ∈ Q '' (reflection u '' Set.range X) := ⟨y, hy, rfl⟩
      rw [h] at hy'
      obtain ⟨z, hz, hzy⟩ := hy'
      exact (Q.injective hzy) ▸ hz
    · intro hy
      have hy' : Q y ∈ Q '' Set.range X := ⟨y, hy, rfl⟩
      rw [← h] at hy'
      obtain ⟨z, hz, hzy⟩ := hy'
      exact (Q.injective hzy) ▸ hz
  · intro h
    rw [h]

lemma glue_mirrorCount_orth_iff (X : Points 7) (Q : O) (m : ℕ) :
    mirrorCount (fun i => Q (X i)) m ↔ mirrorCount X m := by
  unfold mirrorCount
  constructor
  · rintro ⟨u, ⟨hu, hpres⟩, hcard⟩
    refine ⟨Q.symm u, ⟨?_, ?_⟩, ?_⟩
    · simpa using hu
    · have hp := (glue_preserves_orth_iff X Q (Q.symm u)).mp (by simpa using hpres)
      simpa using hp
    · have hfix := glue_fixed_orth X Q (Q.symm u)
      rw [show Q (Q.symm u) = u from by simp] at hfix
      rw [hfix, Set.ncard_image_of_injective _ Q.injective] at hcard
      exact hcard
  · rintro ⟨u, ⟨hu, hpres⟩, hcard⟩
    refine ⟨Q u, ⟨by simpa using hu, ?_⟩, ?_⟩
    · exact (glue_preserves_orth_iff X Q u).mpr hpres
    · rw [glue_fixed_orth, Set.ncard_image_of_injective _ Q.injective]
      exact hcard

lemma glue_mirrorCount_perm_iff (X : Points 7) (σ : Equiv.Perm (Fin 7)) (m : ℕ) :
    mirrorCount (fun i => X (σ i)) m ↔ mirrorCount X m := by
  unfold mirrorCount
  have hMirror : ∀ u : E, Mirror (fun i => X (σ i)) u ↔ Mirror X u := by
    intro u; unfold Mirror Preserves; rw [glue_range_perm]
  have hfixed : ∀ u : E, fixed (fun i => X (σ i)) u = fixed X u := by
    intro u; unfold fixed; rw [glue_range_perm]
  simp only [hMirror, hfixed]

lemma glue_configuration_orth_iff (X : Points 7) (Q : O) :
    Configuration (fun i => Q (X i)) ↔ Configuration X := by
  constructor
  · intro h
    refine ⟨fun i j hij => h.1 (by simp [hij]), fun i => ?_⟩
    have := h.2 i
    rwa [Q.norm_map] at this
  · intro h
    refine ⟨fun i j hij => h.1 (Q.injective hij), fun i => ?_⟩
    rw [Q.norm_map]
    exact h.2 i

lemma glue_configuration_perm_iff (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    Configuration (fun i => X (σ i)) ↔ Configuration X := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h' : X (σ (σ.symm i)) = X (σ (σ.symm j)) := by simpa using hij
      have := h.1 h'
      simpa using this
    · have := h.2 (σ.symm i)
      simpa using this
  · intro h
    refine ⟨fun i j hij => ?_, fun i => h.2 (σ i)⟩
    exact σ.injective (h.1 hij)

/-! ## Penalty invariance and restricted minimizers -/

lemma glue_mirrorPenalty_orth (f : ℝ → ℝ) (a b : ℝ) (X : Points 7) (Q : O) :
    mirrorPenalty f a b (fun i => Q (X i)) = mirrorPenalty f a b X := by
  unfold mirrorPenalty
  rw [energy_orth, centroid_norm_orth, frameError_orth]

lemma glue_mirrorPenalty_perm (f : ℝ → ℝ) (a b : ℝ) (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    mirrorPenalty f a b (fun i => X (σ i)) = mirrorPenalty f a b X := by
  unfold mirrorPenalty
  rw [energy_perm, centroid_norm_perm, frameError_perm]

/-- Restricted minimizers of `mirrorPenalty f a b` among mirror-symmetric
configurations with one fixed point. -/
def RestrictedMin (f : ℝ → ℝ) (a b : ℝ) (X : Points 7) : Prop :=
  Configuration X ∧ mirrorCount X 1 ∧
    ∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
      mirrorPenalty f a b X ≤ mirrorPenalty f a b Y

lemma glue_restrictedMin_orth_iff (f : ℝ → ℝ) (a b : ℝ) (X : Points 7) (Q : O) :
    RestrictedMin f a b (fun i => Q (X i)) ↔ RestrictedMin f a b X := by
  unfold RestrictedMin
  rw [glue_configuration_orth_iff, glue_mirrorCount_orth_iff]
  have hmin : (∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
      mirrorPenalty f a b (fun i => Q (X i)) ≤ mirrorPenalty f a b Y) ↔
      (∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
        mirrorPenalty f a b X ≤ mirrorPenalty f a b Y) := by
    rw [glue_mirrorPenalty_orth]
  simp only [hmin]

lemma glue_restrictedMin_perm_iff (f : ℝ → ℝ) (a b : ℝ) (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    RestrictedMin f a b (fun i => X (σ i)) ↔ RestrictedMin f a b X := by
  unfold RestrictedMin
  rw [glue_configuration_perm_iff, glue_mirrorCount_perm_iff]
  have hmin : (∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
      mirrorPenalty f a b (fun i => X (σ i)) ≤ mirrorPenalty f a b Y) ↔
      (∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
        mirrorPenalty f a b X ≤ mirrorPenalty f a b Y) := by
    rw [glue_mirrorPenalty_perm]
  simp only [hmin]

/-! ## The first design at arc parameter zero -/

lemma glue_isDesign2_iff_centered_frameError (X : Points 7) :
    IsDesign2 X ↔ (∑ i, X i = 0) ∧ frameError X = 0 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    unfold frameError
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [h.2 a b, sub_self, zero_pow two_ne_zero]
  · rintro ⟨h0, hf⟩
    refine ⟨h0, fun a b => ?_⟩
    unfold frameError at hf
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun a : Fin 3 => ∑ b : Fin 3,
        ((∑ i, X i a * X i b) - (if a = b then (7 : ℝ) / 3 else 0)) ^ 2)
      (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)).mp hf a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun b : Fin 3 =>
        ((∑ i, X i a * X i b) - (if a = b then (7 : ℝ) / 3 else 0)) ^ 2)
      (fun b _ => sq_nonneg _)).mp h1 b (Finset.mem_univ b)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)

lemma glue_mirrorPenalty_eq_energy_of_isDesign2 (f : ℝ → ℝ) (a b : ℝ) {X : Points 7}
    (h : IsDesign2 X) : mirrorPenalty f a b X = Energy (dot f) X := by
  obtain ⟨h0, hf⟩ := (glue_isDesign2_iff_centered_frameError X).mp h
  simp [mirrorPenalty, h0, hf]

lemma glue_hasType_designArc_zero_of (hM320 : M320) :
    HasType (designArc 0) C2v [1, 2, 4] := by
  have href : HasType reference7 C2v [1, 2, 4] := hM320.2.2.1
  have hs : shape (designArc 0) = shape reference7 := V811.arc_zero
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff (designArc 0) reference7).mp hs
  have h1 : HasType (fun i => reference7 (σ i)) C2v [1, 2, 4] :=
    (glue_hasType_perm_iff reference7 σ C2v [1, 2, 4]).mp href
  have h2 : HasType (fun i => Q (reference7 (σ i))) C2v [1, 2, 4] :=
    (glue_hasType_orth_iff (fun i => reference7 (σ i)) Q C2v [1, 2, 4]).mp h1
  convert h2 using 1
  funext i
  exact hQ i

lemma glue_hasType_designArc_zero : HasType (designArc 0) C2v [1, 2, 4] :=
  glue_hasType_designArc_zero_of Sphere.Work.M815.Proofs320.verifiedM320


/-! ## Subsequence extraction and sequential assembly -/

lemma glue_exists_subseq_const_finset {α : Type*} [DecidableEq α]
    (s : Finset α) (g : ℕ → α) (hg : ∀ n, g n ∈ s) :
    ∃ a ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, g (φ k) = a := by
  classical
  revert g
  refine Finset.induction_on s ?_ ?_
  · intro g hg; simp at hg
  · intro a s ha ih g hg
    by_cases hs : ∀ n, g n ∈ s
    · obtain ⟨b, hb, φ, hφ, hconst⟩ := ih g hs
      exact ⟨b, Finset.mem_insert_of_mem hb, φ, hφ, hconst⟩
    · have hunion : ∀ n, g n ∈ ({a} : Set α) ∪ (s : Set α) := by
        intro n
        have := hg n
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr h
      obtain ⟨φ, hφ | hφ⟩ :=
        Nat.exists_subseq_of_forall_mem_union (s := ({a} : Set α)) (t := (s : Set α)) g hunion
      · refine ⟨a, Finset.mem_insert_self a s, φ, φ.strictMono, fun k => ?_⟩
        exact hφ k
      · obtain ⟨b, hb, ψ, hψ, hconst⟩ := ih (fun n => g (φ n)) hφ
        refine ⟨b, Finset.mem_insert_of_mem hb, fun k => φ (ψ k), ?_, fun k => ?_⟩
        · exact φ.strictMono.comp hψ
        · exact hconst k

lemma glue_exists_subseq_const_perm (σ : ℕ → Equiv.Perm (Fin 7)) :
    ∃ τ : Equiv.Perm (Fin 7), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, σ (φ k) = τ := by
  obtain ⟨τ, -, φ, hφ, hconst⟩ :=
    glue_exists_subseq_const_finset Finset.univ σ (fun n => Finset.mem_univ _)
  exact ⟨τ, φ, hφ, hconst⟩

/-- Compactness of the unit sphere in `(E)^7`: unit-norm sequences have a
convergent subsequence. -/
lemma glue_exists_subseq_tendsto_points7 (X : ℕ → Points 7)
    (hX : ∀ n i, ‖X n i‖ = 1) :
    ∃ Y : Points 7, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => X (φ k)) atTop (𝓝 Y) := by
  classical
  let s : (i : Fin 7) → Set E := fun _ => Metric.closedBall (0 : E) 1
  have hs : IsCompact (Set.univ.pi s) :=
    isCompact_univ_pi (fun i => isCompact_closedBall (x := (0 : E)) (r := 1))
  have hmem : ∀ n, X n ∈ Set.univ.pi s := by
    intro n
    rw [Set.mem_univ_pi]
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq (hX n i)
  obtain ⟨Y, -, φ, hφ, ht⟩ := hs.tendsto_subseq hmem
  exact ⟨Y, φ, hφ, ht⟩

/-- Sequential form of the threshold conclusion of M815. -/
lemma glue_m815_of_eventually {f : ℝ → ℝ}
    (h : ∀ (a b : ℕ → ℝ) (X : ℕ → Points 7),
      Tendsto a atTop atTop → Tendsto b atTop atTop →
      (∀ n, RestrictedMin f (a n) (b n) (X n)) →
      ∀ᶠ n in atTop, HasType (X n) C2v [1, 2, 4]) :
    ∃ L : ℝ, 0 < L ∧ ∀ a b : ℝ, L < a → L < b → ∀ X : Points 7,
      Configuration X → mirrorCount X 1 →
      (∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
        mirrorPenalty f a b X ≤ mirrorPenalty f a b Y) →
      HasType X C2v [1, 2, 4] := by
  classical
  by_contra hcon
  push_neg at hcon
  have hseq : ∀ n : ℕ, ∃ a b : ℝ, ∃ X : Points 7,
      (n : ℝ) + 1 < a ∧ (n : ℝ) + 1 < b ∧ RestrictedMin f a b X ∧
        ¬ HasType X C2v [1, 2, 4] := by
    intro n
    obtain ⟨a, b, ha, hb, X, hC, hm, hmin, hnot⟩ := hcon ((n : ℝ) + 1) (by positivity)
    exact ⟨a, b, X, ha, hb, ⟨hC, hm, hmin⟩, hnot⟩
  choose a b X hdata using hseq
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun n => le_of_lt (hdata n).1) hnat
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun n => le_of_lt (hdata n).2.1) hnat
  have hR : ∀ n, RestrictedMin f (a n) (b n) (X n) := fun n => (hdata n).2.2.1
  have hH : ∀ n, ¬ HasType (X n) C2v [1, 2, 4] := fun n => (hdata n).2.2.2
  obtain ⟨n, hn⟩ := (h a b X ha hb hR).exists
  exact hH n hn

/-- Localization component: restricted minimizers converge in shape to `designArc 0`. -/
def LocSeq (f : ℝ → ℝ) : Prop :=
  ∀ (a b : ℕ → ℝ) (X : ℕ → Points 7),
    Tendsto a atTop atTop → Tendsto b atTop atTop →
    (∀ n, RestrictedMin f (a n) (b n) (X n)) →
    Tendsto (fun n => dist (shape (X n)) (shape (designArc 0))) atTop (𝓝 0)

/-- Local type component: near `designArc 0`, restricted minimizers have type `C2v [1,2,4]`. -/
def LocalTypeSeq (f : ℝ → ℝ) : Prop :=
  ∀ (a b : ℕ → ℝ) (X : ℕ → Points 7),
    Tendsto a atTop atTop → Tendsto b atTop atTop →
    (∀ n, RestrictedMin f (a n) (b n) (X n)) →
    Tendsto (fun n => dist (shape (X n)) (shape (designArc 0))) atTop (𝓝 0) →
    ∀ᶠ n in atTop, HasType (X n) C2v [1, 2, 4]

theorem glue_m815_of_components
    (hloc : ∀ f, (∃ k, FiniteSpectrum f k) → LocSeq f)
    (hltype : ∀ f, (∃ k, FiniteSpectrum f k) → LocalTypeSeq f) :
    M815 := by
  intro f hf
  apply glue_m815_of_eventually
  intro a b X ha hb hR
  exact hltype f hf a b X ha hb hR (hloc f hf a b X ha hb hR)

end Sphere.Work.M815
