import SphereWork.M812.Core

namespace Sphere.Work.M812

open Sphere Sphere.Tasks

private def vtreeCert : VTree := (VTree.split (VTree.split (VTree.leaf (UTree.split (UTree.split UTree.leaf UTree.leaf) (UTree.split UTree.leaf UTree.leaf))) (VTree.leaf (UTree.split (UTree.split UTree.leaf UTree.leaf) (UTree.split UTree.leaf UTree.leaf)))) (VTree.split (VTree.leaf (UTree.split (UTree.split UTree.leaf UTree.leaf) (UTree.split UTree.leaf UTree.leaf))) (VTree.leaf (UTree.split (UTree.split UTree.leaf UTree.leaf) (UTree.split UTree.leaf (UTree.split UTree.leaf UTree.leaf))))))

private theorem vtreeCert_ok : checkVTree 0 t0Hi vtreeCert = true := by decide +kernel

private theorem refMxList_le : ∀ p ∈ refIV, p.1.v.h ≤ refMxZ := by decide +kernel

private lemma truncSumR_ref_zero_of_ge {u : ℝ} (hu : (refMxZ : ℝ) ≤ (S_val : ℝ) * u) :
    truncSumR (shellsR 0) u = 0 := by
  have hmap : truncSumR (shellsR 0) u = (shellsRJet.map fun q => (q.2 : ℝ) * (max 0 (q.1.1 0 - u)) ^ 2).sum := by
    rw [← shellsRJet_val 0, truncSumR_map_eq]
  rw [hmap]
  exact truncZero_of_forall2 (shellsJ_hasJ ref_shellsJOk inIV_zero)
    (fun p hp => by exact_mod_cast refMxList_le p hp) hu

private lemma one_fifty_le_t0Hi : (1 / 50 : ℝ) ≤ (t0Hi : ℝ) / S_val := by
  unfold t0Hi S_val; norm_num

private lemma inIV_of_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 50)) : InIV ⟨0, t0Hi⟩ s := by
  have hS := S_posR
  have hhi : s ≤ (t0Hi : ℝ) / S_val := le_trans hs.2 one_fifty_le_t0Hi
  refine ⟨by push_cast; linarith [mul_nonneg hS.le hs.1], ?_⟩
  exact (le_div_iff₀' hS).mp hhi

private lemma mono_of_nonneg_deriv2 {f f' f'' : ℝ → ℝ}
    (hz : f' 0 = 0)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 50), HasDerivAt f (f' s) s)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 50), HasDerivAt f' (f'' s) s)
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 50), 0 < f'' s)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) (1 / 50)) : f 0 ≤ f v := by
  have hm1 : MonotoneOn f' (Set.Icc 0 (1 / 50)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 50))
    · exact fun s hs => (h2 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (h2 s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsI := interior_subset hs
      rw [(h2 s hsI).deriv]
      exact (hp s hsI).le
  have hnn : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 50), 0 ≤ f' s := fun s hs => by
    have := hm1 ⟨le_rfl, by norm_num⟩ hs hs.1
    linarith
  have hm0 : MonotoneOn f (Set.Icc 0 (1 / 50)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 50))
    · exact fun s hs => (h1 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (h1 s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsI := interior_subset hs
      rw [(h1 s hsI).deriv]
      exact hnn s hsI
  exact hm0 ⟨le_rfl, by norm_num⟩ hv hv.1

theorem m812_cert_sound {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) (1 / 50)) :
    (∀ u : ℝ, (cutM35 : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) ∧
    (((shellsR 0)[0]!).1 ≤ ((shellsR v)[0]!).1 ∧ ((shellsR 0)[11]!).1 ≤ ((shellsR v)[11]!).1 ∧
      ∀ i : ℕ, i < 12 → i ≠ 0 → i ≠ 11 →
        (cutM35 : ℝ) ≤ (S_val : ℝ) * ((shellsR v)[i]!).1 ∧
        (cutM35 : ℝ) ≤ (S_val : ℝ) * ((shellsR 0)[i]!).1) := by
  have ht := checkVTree_sound vtreeCert (by unfold t0Hi S_val; decide) vtreeCert_ok
  have hS := S_posR
  have hv_iv := inIV_of_Icc hv
  have h0_iv : InIV ⟨0, t0Hi⟩ 0 := inIV_of_Icc ⟨le_rfl, by norm_num⟩
  refine ⟨fun u hu => ?_, ?_⟩
  · rcases le_or_gt ((S_val : ℝ) * u) (refMxZ : ℝ) with hle | hgt
    · have hm := ht.1 u ⟨hu, hle⟩
      have hmn : MonotoneOn (fun s => truncSumR (shellsR s) u) (Set.Icc 0 (1 / 50)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 50))
        · exact fun s hs => ((ht.2 s (inIV_of_Icc hs)).1 u).continuousAt.continuousWithinAt
        · exact fun s hs => ((ht.2 s (inIV_of_Icc (interior_subset hs))).1 u).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsI := interior_subset hs
          have hs_iv := inIV_of_Icc hsI
          rw [((ht.2 s hs_iv).1 u).deriv]
          have h0_mem : (0 : ℝ) ∈ Set.Icc ((0 : ℤ) / S_val : ℝ) ((t0Hi : ℝ) / S_val) :=
            ⟨by norm_num, by unfold t0Hi S_val; norm_num⟩
          have hs_mem : s ∈ Set.Icc ((0 : ℤ) / S_val : ℝ) ((t0Hi : ℝ) / S_val) :=
            ⟨by simp [hsI.1], le_trans hsI.2 one_fifty_le_t0Hi⟩
          have hd_le := hm h0_mem hs_mem hsI.1
          linarith [derivSum_zero u]
      exact hmn ⟨le_rfl, by norm_num⟩ hv hv.1
    · rw [truncSumR_ref_zero_of_ge hgt.le]
      exact truncSumR_nonneg_shells v u
  · have h0_mono := mono_of_nonneg_deriv2 r0_r11_even_deriv0.1
      (fun s hs => (ht.2 s (inIV_of_Icc hs)).2.2.2.1)
      (fun s hs => (ht.2 s (inIV_of_Icc hs)).2.2.2.2.1)
      (fun s hs => (ht.2 s (inIV_of_Icc hs)).2.1) hv
    have h11_mono := mono_of_nonneg_deriv2 r0_r11_even_deriv0.2
      (fun s hs => (ht.2 s (inIV_of_Icc hs)).2.2.2.2.2.1)
      (fun s hs => (ht.2 s (inIV_of_Icc hs)).2.2.2.2.2.2.1)
      (fun s hs => (ht.2 s (inIV_of_Icc hs)).2.2.1) hv
    have h0_eq : ∀ s : ℝ, (shellsRJet[0]!).1.1 s = ((shellsR s)[0]!).1 := fun s => by
      have h1 : (shellsRJet[0]!).1.1 s = ((shellsRJet.map fun p => (p.1.1 s, p.2))[0]!).1 := by simp [shellsRJet]
      rw [h1, shellsRJet_val s]
    have h11_eq : ∀ s : ℝ, (shellsRJet[11]!).1.1 s = ((shellsR s)[11]!).1 := fun s => by
      have h1 : (shellsRJet[11]!).1.1 s = ((shellsRJet.map fun p => (p.1.1 s, p.2))[11]!).1 := by simp [shellsRJet]
      rw [h1, shellsRJet_val s]
    rw [h0_eq 0, h0_eq v] at h0_mono
    rw [h11_eq 0, h11_eq v] at h11_mono
    exact ⟨h0_mono, h11_mono, fun i hi hne0 hne11 =>
      ⟨(ht.2 v hv_iv).2.2.2.2.2.2.2 i hi hne0 hne11, (ht.2 0 h0_iv).2.2.2.2.2.2.2 i hi hne0 hne11⟩⟩

end Sphere.Work.M812
