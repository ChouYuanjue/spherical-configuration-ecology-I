import SphereTasks.Part2
import SphereFinite

open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M211Aux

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

lemma realize (n : ℕ) (X : Points n) :
    Realizable X ↔ ∃ f, Spectrum f ∧ Minimum (dot f) X := by
  constructor
  · rintro ⟨V,hV,hm⟩
    have he : ∀ t : ℝ, t < 1 → V (2-2*t) = V (2-2*t) + 0 := fun _ _ => (add_zero _).symm
    exact ⟨fun t => V (2-2*t), ⟨V,hV,0,he⟩,
      (chord_iff (f := fun t => V (2-2*t)) he).mpr hm⟩
  · rintro ⟨f,⟨V,hV,c,he⟩,hm⟩
    exact ⟨V,hV,(chord_iff he).mp hm⟩

end M211Aux

open M211Aux

theorem verifiedM211 (hM201 : M201) (hM203 : M203) (hM210 : M210) : M211 := by
  refine ⟨?_,realize⟩
  intro n hn X
  have h2 : 2 ≤ n := by omega
  constructor
  · intro h
    obtain ⟨f,hf,hm⟩ := (realize n X).mp h
    obtain ⟨μ,c,hμ,he⟩ := (hM201 f).mp hf
    have hL : Minimum (dot (Laplace μ)) X :=
      (shift (f := f) (K := dot (Laplace μ)) c (fun _ hy _ _ hij => he _ (inner_lt hy hij))).mp hm
    have hc := ((hM203 n h2 μ hμ).2 X hm.1).2.mpr hL
    obtain ⟨k,w,a,hp,hk,_,hcomp⟩ := hM210 n X μ h2 hm.1 hμ
    refine ⟨k,hk,hp.1,w,a,hp.2.2,hp.2.1,hm.1,?_⟩
    intro Y hy
    exact (hcomp Y hy.2).1 (hc.2 Y hy.2)
  · rintro ⟨k,_,hk⟩
    exact finite_sound n k X hk

end Sphere.Proofs
