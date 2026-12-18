/- Grouping coincident frequencies as in Finite.lean.
   Adapted from SphereWork/M505/ by @qq290637843 (PR #811),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereTasks.Part5
import SphereFinite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs.M506Work
open Sphere.Tasks

lemma inner_lt_one_of_config {n : ℕ} {X : Points n} (hX : Configuration X)
    {i j : Fin n} (h : i < j) : ⟪X i,X j⟫ < 1 := by
  have hn : 0 < ‖X i - X j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h.ne (hX.1 e))
  have hsq := sq_pos_of_pos hn
  rw [norm_sub_sq_real,hX.2 i,hX.2 j] at hsq
  linarith

lemma moment_offset {n : ℕ} {X : Points n} (hX : Configuration X)
    {f g : ℝ → ℝ} {c : ℝ} (h : ∀ t < 1, f t = c + g t) :
    Energy (dot f) X = (∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c) +
      Energy (dot g) X := by
  unfold Energy dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact h _ (inner_lt_one_of_config hX (Finset.mem_filter.mp hj).2)

lemma minimum_congr_offset {n : ℕ} {X : Points n}
    {f g : ℝ → ℝ} {c : ℝ} (h : ∀ t < 1, f t = c + g t)
    (hm : Minimum (dot f) X) : Minimum (dot g) X := by
  refine ⟨hm.1, fun Y hY => ?_⟩
  have hy := hm.2 Y hY
  rw [moment_offset hm.1 h, moment_offset hY h] at hy
  exact le_of_add_le_add_left hy

/-- Positive exponential mixtures remain admissible after identical exponents are grouped. -/
theorem finite_of_mixture {n : ℕ} {X : Points n} {ι : Type}
    [Fintype ι] [Nonempty ι] (w lam : ι → ℝ)
    (hw : ∀ i, 0 < w i ∧ 0 < lam i)
    (hm : Minimum (dot (fun t => ∑ i, w i * Real.exp (lam i * t))) X) :
    FiniteRealizable X := by
  classical
  let I : Finset ℝ := Finset.univ.image lam
  have hI (i : ι) : lam i ∈ I := Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩
  have hn : I.Nonempty := ⟨lam (Classical.choice inferInstance), hI _⟩
  let e : Fin I.card ≃ ↥I := (Finset.equivFinOfCardEq rfl).symm
  let W (l : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => lam i = l), w i
  have hpos (l : ℝ) (hl : l ∈ I) : 0 < W l ∧ 0 < l := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hl
    refine ⟨Finset.sum_pos (fun i _ => (hw i).1) ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩, ?_⟩
    exact hj ▸ (hw j).2
  have hs (t : ℝ) :
      (∑ j : Fin I.card, W (e j).val * Real.exp ((e j).val * t)) =
        ∑ i, w i * Real.exp (lam i * t) := by
    calc
      _ = ∑ x : ↥I, W x.val * Real.exp (x.val * t) :=
        Equiv.sum_comp e (fun x : ↥I => W x.val * Real.exp (x.val*t))
      _ = ∑ l ∈ I, W l * Real.exp (l*t) := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach I (fun l => W l * Real.exp (l*t))
      _ = ∑ l ∈ I, ∑ i ∈ Finset.univ.filter (fun i => lam i = l),
          w i * Real.exp (lam i*t) := by
        apply Finset.sum_congr rfl
        intro l _
        unfold W
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun i _ => hI i) _
  refine ⟨I.card, Finset.card_pos.mpr hn, (fun j => W (e j).val), (fun j => (e j).val),
    (fun j => hpos _ (e j).property), ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · simpa only [hs] using hm

theorem finite_of_spectrum_minimum {n k : ℕ} {f : ℝ → ℝ} {X : Points n}
    (hf : FiniteSpectrum f k) (hm : Minimum (dot f) X) : FiniteRealizable X := by
  obtain ⟨hk,w,lam,c,hw,h⟩ := hf
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  apply finite_of_mixture w lam hw
  apply minimum_congr_offset (f:=f) (c:=c) _ hm
  simpa [expPot] using h

theorem finite_of_augmented_minimum {n k m : ℕ}
    {f : ℝ → ℝ} {z : Vec m} {X : Points n}
    (hf : FiniteSpectrum f k) (hz : ∀ i, 0 < z i)
    (hm : Minimum (dot (withNodes f z)) X) : FiniteRealizable X := by
  obtain ⟨hk,w,lam,c,hw,h⟩ := hf
  let : Nonempty (Fin k ⊕ Fin m) := ⟨Sum.inl ⟨0,hk⟩⟩
  let W : Fin k ⊕ Fin m → ℝ := Sum.elim w z
  let Λ : Fin k ⊕ Fin m → ℝ := Sum.elim lam (fun j => (j.val+1 : ℝ))
  have hpos (i : Fin k ⊕ Fin m) : 0 < W i ∧ 0 < Λ i := by
    rcases i with j | j
    · exact hw j
    · exact ⟨hz j, by change 0 < (j.val : ℝ) + 1; positivity⟩
  apply finite_of_mixture W Λ hpos
  apply minimum_congr_offset (f:=withNodes f z) (c:=c) _ hm
  intro t ht
  rw [Fintype.sum_sum_type]
  simp only [withNodes,h t ht,expPot,W,Λ,Sum.elim_inl,Sum.elim_inr,add_assoc]

theorem realizes_of_finite {n : ℕ} {X : Points n} (h : FiniteRealizable X) :
    Realizable X := by
  obtain ⟨k,hk⟩ := h
  exact finite_sound n k X hk

end Sphere.Proofs.M506Work
