import SphereTasks.Part1B

namespace Sphere.Proofs
open Sphere.Tasks
open scoped BigOperators

namespace M144Work

private lemma continuous_sup'_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∀ hs : s.Nonempty, Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro hs
    simp at hs
  | @insert a s ha ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a
    · have heq : (fun x => (insert a s).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hs' (fun i => f i x)) := by
        ext x
        exact Finset.sup'_insert hs' (fun i => f i x)
      rw [heq]
      exact (hf a).max (ih hs')

end M144Work
open M144Work

theorem verifiedM144 : M144 := by
  intro d k hk J hbal
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun x => ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    refine ⟨⟨0, hk⟩, ?_⟩
    rw [hx0, norm_zero, mul_zero, (J ⟨0, hk⟩).map_zero]
  · have hdp : 0 < d := Nat.pos_of_ne_zero hd
    let e₀ : Vec d := fun _ => 1
    have he₀ : ‖e₀‖ = 1 := by
      refine le_antisymm ?_ ?_
      · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by norm_num
      · simpa [e₀] using norm_le_pi_norm e₀ ⟨0, hdp⟩
    have hsphere_ne : (Metric.sphere (0 : Vec d) 1).Nonempty := ⟨e₀, by simpa using he₀⟩
    have hsphere_comp : IsCompact (Metric.sphere (0 : Vec d) 1) := isCompact_sphere 0 1
    have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let g : Vec d → ℝ := fun x => (Finset.univ : Finset (Fin k)).sup' hne_univ (fun i => J i x)
    have hg_cont : Continuous g :=
      continuous_sup'_finset Finset.univ (fun i x => J i x) (fun i => (J i).continuous) hne_univ
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      hsphere_comp.exists_isMinOn hsphere_ne hg_cont.continuousOn
    have hg_pos : 0 < g x₀ := by
      by_contra hle
      rw [not_lt] at hle
      have hle_i (i : Fin k) : J i x₀ ≤ 0 :=
        (Finset.le_sup' (fun i => J i x₀) (Finset.mem_univ i)).trans hle
      obtain ⟨hker, p, hp_pos, hp_sum⟩ := hbal
      have hnonpos (i : Fin k) : p i * J i x₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hp_pos i).le (hle_i i)
      have hneg_sum : ∑ i : Fin k, -(p i * J i x₀) = 0 := by
        rw [Finset.sum_neg_distrib, hp_sum x₀, neg_zero]
      have hneg_zero :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => neg_nonneg.mpr (hnonpos i)).mp hneg_sum
      have hx₀_zero : x₀ = 0 := hker x₀ fun i => by
        have hzi := hneg_zero i (Finset.mem_univ i)
        have hpJ : p i * J i x₀ = 0 := by linarith
        exact (mul_eq_zero.mp hpJ).resolve_left (hp_pos i).ne'
      have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀_mem
      rw [hx₀_zero, norm_zero] at hx₀_norm
      norm_num at hx₀_norm
    refine ⟨g x₀, hg_pos, fun x => ?_⟩
    by_cases hx0 : x = 0
    · refine ⟨⟨0, hk⟩, ?_⟩
      simp [hx0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : Vec d := (‖x‖⁻¹) • x
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hu_mem : u ∈ Metric.sphere (0 : Vec d) 1 := by simpa using hu_norm
      have hmin : g x₀ ≤ g u := hx₀_min hu_mem
      obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' hne_univ (fun i => J i u)
      dsimp only [g] at hmin
      rw [hi_eq] at hmin
      have him : J i u = ‖x‖⁻¹ * J i x := by
        dsimp only [u]
        rw [(J i).map_smul, smul_eq_mul]
      rw [him] at hmin
      refine ⟨i, ?_⟩
      calc
        g x₀ * ‖x‖ ≤ (‖x‖⁻¹ * J i x) * ‖x‖ := mul_le_mul_of_nonneg_right hmin hx_pos.le
        _ = J i x := by field_simp [hx_pos.ne']

end Sphere.Proofs
