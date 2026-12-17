import SphereTasks.Finals
import SphereTasks.Part1A
import SphereTasks.Part2
import SphereFinite
import Mathlib.Tactic.Linarith

noncomputable section
open scoped RealInnerProductSpace
open Set

namespace Sphere.Proofs
open Sphere.Tasks

namespace M227Aux



/-- The shift of every edge contributes the same constant on a fixed vertex set. -/
lemma shift {n : ℕ} {X : Points n} {K : E → E → ℝ} {f : ℝ → ℝ} (c : ℝ)
    (h : ∀ Y : Points n, Configuration Y → ∀ i j, i < j →
      f ⟪Y i,Y j⟫ = c + K (Y i) (Y j)) :
    Minimum (dot f) X ↔ Minimum K X := by
  let C := ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c
  have eq (Y : Points n) (hy : Configuration Y) :
      Energy (dot f) Y = C + Energy K Y := by
    unfold Energy C
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => h Y hy i j (Finset.mem_filter.mp hj).2
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨hx,fun Y hy => ?_⟩
    simpa only [eq X hx, eq Y hy, add_le_add_iff_left] using hm Y hy
  · rintro ⟨hx,hm⟩
    refine ⟨hx,fun Y hy => ?_⟩
    rw [eq X hx, eq Y hy]
    exact add_le_add_right (hm Y hy) _

lemma inner_lt {n : ℕ} {Y : Points n} (hy : Configuration Y) {i j : Fin n} (hij : i < j) :
    ⟪Y i,Y j⟫ < 1 := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij.ne)))
  rw [norm_sub_sq_real, hy.2 i, hy.2 j] at hp
  linarith

lemma chord_iff {n : ℕ} {X : Points n} {f V : ℝ → ℝ} {c : ℝ}
    (h : ∀ t : ℝ, t < 1 → f t = V (2-2*t) + c) :
    Minimum (dot f) X ↔ Minimum (chord V) X := by
  apply shift c
  intro Y hy i j hij
  rw [h _ (inner_lt hy hij), chord, norm_sub_sq_real, hy.2 i, hy.2 j, add_comm c]
  congr 2
  ring

lemma compact_half : CompactRivals HalfSet := by
  classical
  let K := {Y : Points 8 | UnitPoints Y} ×ˢ Metric.sphere (0:E) 1
  have hc : IsCompact K := by
    apply IsCompact.prod _ (isCompact_sphere _ _)
    convert isCompact_pi_infinite (ι := Fin 8) (X := fun _ => E)
      (fun _ => isCompact_sphere (0:E) 1) using 1
    ext Y
    simp [UnitPoints,Metric.mem_sphere]
  let C (σ : Equiv.Perm (Fin 8)) :=
    {p : Points 8 × E | ∀ i,halfTurn p.2 (p.1 i) = p.1 (σ i)}
  have hclosed (σ : Equiv.Perm (Fin 8)) : IsClosed (C σ) := by
    simp only [C,Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    unfold halfTurn
    apply isClosed_eq <;> fun_prop
  have he : HalfSet = Prod.fst '' (K ∩ ⋃ σ,C σ) := by
    ext Y
    constructor
    · rintro ⟨hy,u,σ,hu,h⟩
      exact ⟨(Y,u),⟨⟨hy,by simpa [Metric.mem_sphere] using hu⟩,
        mem_iUnion.mpr ⟨σ,h⟩⟩,rfl⟩
    · rintro ⟨⟨Y,u⟩,⟨⟨hy,hu⟩,h⟩,rfl⟩
      obtain ⟨σ,hσ⟩ := mem_iUnion.mp h
      exact ⟨hy,u,σ,by simpa [Metric.mem_sphere] using hu,hσ⟩
  refine ⟨he.symm ▸ (hc.inter_right (isClosed_iUnion_of_finite hclosed)).image continuous_fst,
    ?_,fun _ h => h.1⟩
  let e := xyz 1 0 0
  have hself : ⟪e,e⟫ = 1 := by
    rw [PiLp.inner_apply]
    simp [e,xyz,Fin.sum_univ_succ]
  have hu : ‖e‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hself
    nlinarith [norm_nonneg e]
  refine ⟨fun _ => e,(fun _ => hu),e,Equiv.refl _,hu,fun i => ?_⟩
  change halfTurn e e = e
  rw [halfTurn,hself,mul_one,two_smul,add_sub_cancel_right]

lemma half_of_mem {Y : Points 8} (h : Y ∈ HalfSet) : HasHalfTurn Y := by
  obtain ⟨_,u,σ,hu,hσ⟩ := h
  refine ⟨u,hu,?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨σ i,(hσ i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨Y (σ.symm i),⟨_,rfl⟩,by rw [hσ,σ.apply_symm_apply]⟩

lemma mem_of_half {Y : Points 8} (hy : Configuration Y) (h : HasHalfTurn Y) : Y ∈ HalfSet := by
  obtain ⟨u,hu,he⟩ := h
  unfold Preserves at he
  have hσ (i : Fin 8) : ∃ j,halfTurn u (Y i) = Y j := by
    have hm : halfTurn u (Y i) ∈ Set.range Y := he ▸
      (show halfTurn u (Y i) ∈ halfTurn u '' Set.range Y from ⟨Y i,⟨_,rfl⟩,rfl⟩)
    obtain ⟨j,hj⟩ := hm
    exact ⟨j,hj.symm⟩
  choose σ hs using hσ
  have hsur : Function.Surjective σ := by
    intro i
    have hm : Y i ∈ halfTurn u '' Set.range Y := by
      rw [show halfTurn u '' Set.range Y = Set.range Y from he]
      exact ⟨i,rfl⟩
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := hm
    exact ⟨j,hy.1 ((hs j).symm.trans hj)⟩
  exact ⟨hy.2,u,Equiv.ofBijective σ (⟨Finite.injective_iff_surjective.mpr hsur,hsur⟩),hu,hs⟩

end M227Aux

open M227Aux

theorem verifiedM227 (hM204 : M204) (hM210 : M210) (hM211 : M211) (hM226 : M226)
    (hM903 : M903) (hM105 : M105) (hM201 : M201) (hM203 : M203) : M227 := by
  refine ⟨compact_half,?_,?_⟩
  · rintro ⟨V,hV,ht⟩
    let f (t : ℝ) := V (2-2*t)
    have he : ∀ t : ℝ,t < 1 → f t = V (2-2*t) + 0 := fun _ _ => (add_zero _).symm
    obtain ⟨μ,c,hμ,hf⟩ := (hM201 f).mp ⟨V,hV,0,he⟩
    obtain ⟨⟨X,hX⟩,hmin⟩ := hM203 8 (by decide) μ hμ
    have hconf := (hM204 8 (Or.inr rfl)).1 μ hμ
    have hx := hconf X hX
    obtain ⟨k,w,a,hp,hk,_,hcomp⟩ := hM210 8 X μ (by decide) hx hμ
    refine ⟨X,hx,k,w,a,hp,hk,fun i => (hp.2.2 i).2,fun Y hy => ?_⟩
    apply (hcomp Y hy.1).2
    apply lt_of_le_of_ne (hX.2 _ hy.1)
    intro h
    have hc : ClosedMin μ Y := ⟨hy.1,fun Z hz => h.ge.trans (hX.2 Z hz)⟩
    have hyc := hconf Y hc
    have hL := (hmin Y hyc).2.mp hc
    have hm : Minimum (dot f) Y :=
      (shift (f := f) (K := dot (Laplace μ)) c
        (fun _ hz _ _ hij => hf _ (inner_lt hz hij))).mpr hL
    exact hM105.2.1 Y hyc (half_of_mem hy) (ht Y ((chord_iff he).mp hm))
  · rintro ⟨X,hx,k,w,a,hp,_,_,hw⟩
    let f := mixture w a
    let V (d : ℝ) := f (1 - d/2)
    have hV : Admissible V := admissible_mixture hp.1 w a hp.2.2
    refine ⟨V,hV,fun Y hy => ?_⟩
    by_contra hn
    have ht := hM105.1 Y hy.1 (hM903.2.1.2 Y ⟨V,hV,hy⟩ hn)
    have hle : Energy (chord (fun d => f (1-d/2))) Y ≤
        Energy (chord (fun d => f (1-d/2))) X := hy.2 X hx
    rw [chord_energy_eq _ hy.1,chord_energy_eq _ hx] at hle
    exact (hw _ (mem_of_half hy.1 ht)).not_ge hle

end Sphere.Proofs
