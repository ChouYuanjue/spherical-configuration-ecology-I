import SphereTasks.Part8AB
import SphereWork.M815.ArcSym

/-!
# M815: mirror count of the design arc and invariance of `HasType`
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

lemma refl_mirrorNormal_xyz (x y z : ℝ) :
    reflection mirrorNormal (xyz x y z) = xyz x y (-z) := by
  ext i
  fin_cases i <;>
    simp [reflection, mirrorNormal, xyz, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply] <;> ring

lemma refl_designArc (v : ℝ) (i : Fin 7) :
    reflection mirrorNormal (designArc v i) = designArc v (stdPair i) := by
  fin_cases i
  · change reflection mirrorNormal (designArc v 0) = designArc v (stdPair 0)
    rw [stdPair_zero, d0, refl_mirrorNormal_xyz]
    simp
  · change reflection mirrorNormal (designArc v 1) = designArc v (stdPair 1)
    rw [stdPair_one, d1, d2, refl_mirrorNormal_xyz]
  · change reflection mirrorNormal (designArc v 2) = designArc v (stdPair 2)
    rw [stdPair_two, d2, d1, refl_mirrorNormal_xyz]
    simp
  · change reflection mirrorNormal (designArc v 3) = designArc v (stdPair 3)
    rw [stdPair_three, d3, d4, refl_mirrorNormal_xyz]
  · change reflection mirrorNormal (designArc v 4) = designArc v (stdPair 4)
    rw [stdPair_four, d4, d3, refl_mirrorNormal_xyz]
    simp
  · change reflection mirrorNormal (designArc v 5) = designArc v (stdPair 5)
    rw [stdPair_five, d5, d6, refl_mirrorNormal_xyz]
  · change reflection mirrorNormal (designArc v 6) = designArc v (stdPair 6)
    rw [stdPair_six, d6, d5, refl_mirrorNormal_xyz]
    simp

lemma mirrorNormal_norm : ‖mirrorNormal‖ = 1 := by
  have h2 : ‖mirrorNormal‖ ^ 2 = 1 := by
    rw [norm_sq_coord]
    simp [mirrorNormal, xyz]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h2)

lemma designArc_mirrorCount (v : ℝ) : mirrorCount (designArc v) 1 := by
  refine ⟨mirrorNormal, ⟨mirrorNormal_norm, ?_⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨stdPair i, by rw [refl_designArc]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨designArc v (stdPair i), ⟨stdPair i, rfl⟩, ?_⟩
      rw [refl_designArc, stdPair_invol]
  · have hcfg := arc_config v
    have hfixset : fixed (designArc v) mirrorNormal =
        designArc v '' {i : Fin 7 | stdPair i = i} := by
      ext x
      constructor
      · rintro ⟨⟨i, rfl⟩, hx⟩
        refine ⟨i, ?_, rfl⟩
        apply hcfg.1
        rw [refl_designArc] at hx
        exact hx
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        rw [refl_designArc, hi]
    have hset : {i : Fin 7 | stdPair i = i} = {0} := by
      ext i
      fin_cases i <;> simp [stdPair_zero, stdPair_one, stdPair_two, stdPair_three,
        stdPair_four, stdPair_five, stdPair_six]
    rw [hfixset, Set.ncard_image_of_injective _ hcfg.1, hset, Set.ncard_singleton]

/-! ## Invariance of `HasType` under orthogonal maps and relabeling -/

lemma range_orth (X : Points 7) (Q0 : O) :
    Set.range (fun i => Q0 (X i)) = Q0 '' Set.range X := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

lemma range_perm (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    Set.range (fun i => X (σ i)) = Set.range X := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩

lemma preserves_orth_of (X : Points 7) (Q0 U : O) (h : Preserves X U) :
    Preserves (fun i => Q0 (X i)) (fun x => Q0 (U (Q0.symm x))) := by
  unfold Preserves at h ⊢
  rw [range_orth]
  have h1 : (fun x => Q0 (U (Q0.symm x))) '' (Q0 '' Set.range X) =
      (fun x => Q0 (U x)) '' Set.range X := by
    rw [Set.image_image]
    have hc : (fun x => Q0 (U (Q0.symm (Q0 x)))) = fun x => Q0 (U x) := by
      funext x; simp
    rw [hc]
  rw [h1, ← Set.image_image, h]

lemma preserves_orth_symm (X : Points 7) (Q0 U : O)
    (h : Preserves (fun i => Q0 (X i)) U) :
    Preserves X (fun x => Q0.symm (U (Q0 x))) := by
  unfold Preserves at h ⊢
  rw [range_orth] at h
  have h1 : Q0.symm '' (U '' (Q0 '' Set.range X)) =
      (fun x => Q0.symm (U (Q0 x))) '' Set.range X := by
    rw [Set.image_image, Set.image_image]
  rw [← h1, h, Set.image_image]
  ext x; simp

/-- Conjugation `Q0.symm ∘ U ∘ Q0`. -/
def conjO (Q0 U : O) : O := Q0.trans (U.trans Q0.symm)

lemma coe_conjO (Q0 U : O) :
    (conjO Q0 U : E → E) = fun x => Q0.symm (U (Q0 x)) := by
  ext x; rfl

/-- Conjugation `Q0 ∘ U ∘ Q0.symm`. -/
def conjO' (Q0 U : O) : O := Q0.symm.trans (U.trans Q0)

lemma coe_conjO' (Q0 U : O) :
    (conjO' Q0 U : E → E) = fun x => Q0 (U (Q0.symm x)) := by
  ext x; rfl

lemma fullGroup_orth (X : Points 7) (Q0 : O) :
    FullGroup (fun i => Q0 (X i)) =
      {g | ∃ h ∈ FullGroup X, g = fun x => Q0 (h (Q0.symm x))} := by
  ext g
  constructor
  · rintro ⟨⟨U, rfl⟩, hpres⟩
    refine ⟨fun x => Q0.symm (U (Q0 x)), ?_, ?_⟩
    · refine ⟨⟨conjO Q0 U, ?_⟩, ?_⟩
      · rw [coe_conjO]
      · exact preserves_orth_symm X Q0 U hpres
    · ext x; simp
  · rintro ⟨h, ⟨⟨U, hU⟩, hpres⟩, rfl⟩
    have hpresU : Preserves X (U : E → E) := by simpa [hU] using hpres
    refine ⟨⟨conjO' Q0 U, ?_⟩, ?_⟩
    · rw [coe_conjO']
      funext x
      exact congrArg Q0 (congrFun hU (Q0.symm x))
    · simpa only [coe_conjO', ← hU] using preserves_orth_of X Q0 U hpresU

lemma orbit_orth_iff (X : Points 7) (Q0 : O) (p q : E) :
    q ∈ orbit (FullGroup X) p ↔
      Q0 q ∈ orbit (FullGroup (fun i => Q0 (X i))) (Q0 p) := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨fun x => Q0 (h (Q0.symm x)), ?_, ?_⟩
    · rw [fullGroup_orth]
      exact ⟨h, hh, rfl⟩
    · simp
  · rintro ⟨g, hg, hgq⟩
    rw [fullGroup_orth] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    refine ⟨h, hh, ?_⟩
    have := congrArg Q0.symm hgq
    simpa using this

lemma orbit_orth (X : Points 7) (Q0 : O) (p : E) :
    orbit (FullGroup (fun i => Q0 (X i))) (Q0 p) =
      Q0 '' orbit (FullGroup X) p := by
  ext z; constructor
  · rintro hz
    refine ⟨Q0.symm z, ?_, by simp⟩
    exact (orbit_orth_iff X Q0 p (Q0.symm z)).mpr (by simpa using hz)
  · rintro ⟨q, hq, rfl⟩
    exact (orbit_orth_iff X Q0 p q).mp hq

lemma orbitSizes_orth_iff (X : Points 7) (Q0 : O) (L : List ℕ) :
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
      rw [orbit_orth X Q0 (p i), Set.ncard_image_of_injective _ Q0.injective]
      exact hcard
    · intro x hx
      rw [range_orth] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨i, hi, huniq⟩ := hcov y hy
      refine ⟨i, ?_, ?_⟩
      · exact (orbit_orth_iff X Q0 (p i) y).mp hi
      · intro j hj
        apply huniq
        exact (orbit_orth_iff X Q0 (p j) y).mpr hj
  · rintro ⟨p, hp, hcov⟩
    refine ⟨fun i => Q0.symm (p i), ?_, ?_⟩
    · intro i
      obtain ⟨hx, hcard⟩ := hp i
      rw [range_orth] at hx
      obtain ⟨y, hy, hyeq⟩ := hx
      have hmem : Q0.symm (p i) ∈ Set.range X := by
        rw [← hyeq]; simpa using hy
      refine ⟨hmem, ?_⟩
      have h2 : orbit (FullGroup (fun i => Q0 (X i))) (p i) =
          Q0 '' orbit (FullGroup X) (Q0.symm (p i)) := by
        have := orbit_orth X Q0 (Q0.symm (p i))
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
      · exact (orbit_orth_iff X Q0 (Q0.symm (p i)) (X j)).mpr (by simpa using hi)
      · intro j' hj'
        exact huniq j' (by simpa using (orbit_orth_iff X Q0 (Q0.symm (p j')) (X j)).mp hj')

lemma hasType_orth_iff (X : Points 7) (Q0 : O) (G : Set (E → E)) (L : List ℕ) :
    HasType X G L ↔ HasType (fun i => Q0 (X i)) G L := by
  unfold HasType
  constructor
  · rintro ⟨⟨Q, hQ⟩, horb⟩
    refine ⟨⟨Q0.symm.trans Q, ?_⟩, (orbitSizes_orth_iff X Q0 L).mp horb⟩
    have hfun : (fun i => (Q0.symm.trans Q) (Q0 (X i))) = fun i => Q (X i) := by
      funext i; simp
    rw [hfun]
    exact hQ
  · rintro ⟨⟨Q, hQ⟩, horb⟩
    refine ⟨⟨Q0.trans Q, ?_⟩, (orbitSizes_orth_iff X Q0 L).mpr horb⟩
    have hfun : (fun i => (Q0.trans Q) (X i)) = fun i => Q (Q0 (X i)) := by
      funext i; rfl
    rw [hfun]
    exact hQ

lemma fullGroup_perm (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    FullGroup (fun i => X (σ i)) = FullGroup X := by
  unfold FullGroup Preserves
  rw [range_perm]

lemma orbitSizes_perm_iff (X : Points 7) (σ : Equiv.Perm (Fin 7)) (L : List ℕ) :
    OrbitSizes X (FullGroup X) L ↔
      OrbitSizes (fun i => X (σ i)) (FullGroup (fun i => X (σ i))) L := by
  unfold OrbitSizes
  rw [fullGroup_perm, range_perm]

lemma fullGroup_comp_perm_orth (X : Points 7) (σ : Equiv.Perm (Fin 7)) (Q0 : O) :
    FullGroup (fun i => Q0 (X (σ i))) = FullGroup (fun i => Q0 (X i)) := by
  unfold FullGroup Preserves
  have hr : Set.range (fun i => Q0 (X (σ i))) = Set.range (fun i => Q0 (X i)) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩
  rw [hr]

lemma hasType_perm_iff (X : Points 7) (σ : Equiv.Perm (Fin 7)) (G : Set (E → E)) (L : List ℕ) :
    HasType X G L ↔ HasType (fun i => X (σ i)) G L := by
  unfold HasType
  have h1 : (∃ Q : O, FullGroup (fun i => Q (X (σ i))) = G) ↔
      (∃ Q : O, FullGroup (fun i => Q (X i)) = G) := by
    constructor
    · rintro ⟨Q, hQ⟩; exact ⟨Q, by rwa [← fullGroup_comp_perm_orth X σ Q]⟩
    · rintro ⟨Q, hQ⟩; exact ⟨Q, by rwa [fullGroup_comp_perm_orth X σ Q]⟩
  rw [fullGroup_perm, h1]
  exact and_congr_right (fun _ => by
    have := orbitSizes_perm_iff X σ L
    rwa [fullGroup_perm] at this)

end Sphere.Work.M815
