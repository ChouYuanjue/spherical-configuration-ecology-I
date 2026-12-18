import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part8AB
import SphereWork.M819.Assembly

noncomputable section
open Filter Metric Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs
open Sphere Sphere.Tasks
open Sphere.Proofs.M819Work

set_option maxHeartbeats 2000000

theorem verifiedM819 (hM818 : M818) (hM130 : M130) (hM446 : M446) (hM201 : M201) : M819 := by
  intro f q hfin hfam
  obtain ⟨k, hkfin⟩ := hfin
  obtain ⟨F, hFcd, hFeq, hFinF⟩ := exists_global_contDiff_of_finiteSpectrum hkfin
  have hFamF : FamilyMin F q := familyMin_of_eq_on_Iio hFeq hfam
  have hqbounds : sqMin < q ∧ q < (1 : ℝ) / 3 :=
    familyMin_height_bounds k hFinF hFamF hM446
  have hq0 : 0 < q := lt_trans sqMin_pos hqbounds.1
  have hq1 : q < 1 := by linarith [hqbounds.2]
  have hq_gt : (1 : ℝ) / 5 < q := lt_trans sqMin_gt_one_fifth hqbounds.1
  have hq_lt : q < (1 : ℝ) / 3 := hqbounds.2
  let X0 := antiprism q
  have hX0conf : Configuration X0 := antiprism_config hq0 hq1
  have hX0full : FullRank X0 := antiprism_fullRank hq0 hq1
  have hinner_bounds := antiprism_inner_bounds hq0 hq_gt hq_lt
  have hinner0 : ∀ i j : Fin 8, i < j → ⟪X0 i, X0 j⟫ < 1 / 2 :=
    fun i j hij => (hinner_bounds i j hij).2
  obtain ⟨L, rchart0, δchart0, hLinj, hLrange, hr0, hδ0, hchart0⟩ :=
    hM130 8 X0 hX0conf hX0full
  have hLslice : ∀ p : Vec 13, normalSlice X0 (L p) := by
    intro p
    have hp : L p ∈ Set.range L := ⟨p, rfl⟩
    rwa [hLrange] at hp
  obtain ⟨T, hLT, hT⟩ := exists_coord_involution hq0.le L hLinj hLrange
  obtain ⟨δC2v, hδC2vpos, hC2v⟩ :=
    M819Group.exists_delta_not_hasType_of_no_four_fixed hX0conf
      (antiprism_no_four_fixed hq0 hq1)
  by_cases hne : ∃ w : WmSub T, w ≠ 0
  · obtain ⟨c, hcpos, hc_lower⟩ :=
      exists_c_secondVar_lower hM818 hFinF hFamF hLinj hLrange hLT hT hne
    let ΦF : Vec 13 → ℝ := sliceEnergy q L F
    have hΦF_cd : ContDiff ℝ 2 ΦF :=
      sliceEnergy_contDiff L hq0 hq1 hLslice hFcd
    have hposF0 : ∀ w : WmSub T,
        c * ‖(w : Vec 13)‖ ^ 2 ≤
          (iteratedFDeriv ℝ 2 ΦF 0 : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13)) := by
      intro w
      rw [sliceEnergy_hessian_eq_secondVar hq0 hq1 hLslice hFcd (w : Vec 13)]
      exact hc_lower w
    obtain ⟨ρF, hρFpos, hnearF⟩ :=
      uniform_second_neighborhood T ΦF hΦF_cd hne hcpos hposF0
    obtain ⟨R, hRpos, C, hCpos, hunif⟩ :=
      uniform_sliceEnergy_hessian_bound hq0 hq1 hLslice T hne hinner0 hFcd
    let c' : ℝ := c / 2
    have hc'pos : 0 < c' := by positivity
    let ρ0 : ℝ := min ρF R
    have hρ0pos : 0 < ρ0 := lt_min hρFpos hRpos
    let δg : ℝ := c / (4 * (C + 1))
    have hδgpos : 0 < δg := by positivity
    let ρcrit : ℝ := ρ0 / (2 * (‖T.toContinuousLinearMap‖ + 1))
    have hρcritpos : 0 < ρcrit := by
      dsimp [ρcrit]
      positivity
    obtain ⟨rchart, δchart, hrchartpos, hrchartle, hδchartpos, hchart⟩ :=
      local_chart_small (n := 8) (X := X0) (L := L)
        hX0conf hX0full hLinj hLslice ρcrit hρcritpos
    let δ : ℝ := min δg (min δchart δC2v)
    have hδpos : 0 < δ := lt_min hδgpos (lt_min hδchartpos hδC2vpos)
    refine ⟨δ, hδpos, ?_⟩
    intro g hg hgclose X hXconf hXdist hstat
    have hδg_le : δ ≤ δg := min_le_left _ _
    have hδchart_le : δ ≤ δchart := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC2v_le : δ ≤ δC2v := le_trans (min_le_right _ _) (min_le_right _ _)
    have hdist_chart : dist X X0 < δchart := lt_of_lt_of_le hXdist hδchart_le
    have hdist_C2v : dist X X0 < δC2v := lt_of_lt_of_le hXdist hδC2v_le
    have hgcloseF : ∀ k : ℕ, k ≤ 2 → ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2),
        |iteratedDeriv k g t - iteratedDeriv k F t| < δg := by
      intro k hk t ht
      have hlt1 : t < 1 := by linarith [ht.2]
      have hfeq := iteratedDeriv_eq_of_eq_on_Iio hFeq hlt1 k hk
      have hlt := hgclose k hk t ht
      rw [hfeq]
      exact lt_of_lt_of_le hlt hδg_le
    have hCδ : C * δg ≤ c / 4 := by
      dsimp [δg]
      have hden : 0 < 4 * (C + 1) := by positivity
      have hle : C * (c / (4 * (C + 1))) ≤ c / 4 := by
        rw [show C * (c / (4 * (C + 1))) = c * C / (4 * (C + 1)) by ring]
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
        nlinarith [hcpos, hCpos]
      exact hle
    have hnear_g : ∀ p : Vec 13, ‖p‖ < ρ0 → ∀ w : WmSub T,
        (c' / 2) * ‖(w : Vec 13)‖ ^ 2 ≤
          (iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
            (fun _ => (w : Vec 13)) := by
      intro p hp w
      have hpF : ‖p‖ < ρF := lt_of_lt_of_le hp (min_le_left _ _)
      have hpR : ‖p‖ ≤ R := le_of_lt (lt_of_lt_of_le hp (min_le_right _ _))
      have hFlow : (c / 2) * ‖(w : Vec 13)‖ ^ 2 ≤
          (iteratedFDeriv ℝ 2 ΦF p : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13)) :=
        hnearF p hpF w
      have hdiff := hunif g hg (le_of_lt hδgpos) hgcloseF p hpR w
      have hdiff' : |(iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
            (fun _ => (w : Vec 13)) -
          (iteratedFDeriv ℝ 2 ΦF p : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13))| ≤
          (c / 4) * ‖(w : Vec 13)‖ ^ 2 := by
        have hmul : C * δg * ‖(w : Vec 13)‖ ^ 2 ≤ (c / 4) * ‖(w : Vec 13)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hCδ (sq_nonneg _)
        exact hdiff.trans hmul
      have htri : (iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
            (fun _ => (w : Vec 13)) ≥
          (iteratedFDeriv ℝ 2 ΦF p : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13)) -
            |(iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
                (fun _ => (w : Vec 13)) -
              (iteratedFDeriv ℝ 2 ΦF p : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13))| := by
        have h1 := neg_abs_le ((iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
            (fun _ => (w : Vec 13)) -
          (iteratedFDeriv ℝ 2 ΦF p : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13)))
        linarith
      calc (c' / 2) * ‖(w : Vec 13)‖ ^ 2
          = c / 4 * ‖(w : Vec 13)‖ ^ 2 := by dsimp [c']; ring
        _ = c / 2 * ‖(w : Vec 13)‖ ^ 2 - c / 4 * ‖(w : Vec 13)‖ ^ 2 := by ring
        _ ≤ (iteratedFDeriv ℝ 2 ΦF p : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13)) -
              |(iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
                  (fun _ => (w : Vec 13)) -
                (iteratedFDeriv ℝ 2 ΦF p : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13))| := by
            linarith
        _ ≤ (iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
              (fun _ => (w : Vec 13)) := htri
    obtain ⟨p, hp_good, hp_unique⟩ := hchart X hXconf (by simpa [dist_comm] using hdist_chart)
    have hpa_norm : ‖p.2‖ < ρcrit := lt_of_lt_of_le hp_good.1 hrchartle
    have hXrepr : ∀ i : Fin 8, X i = p.1 (sliceMap q L p.2 i) := by
      intro i
      have h := hp_good.2.2 i
      simpa [sliceMap] using h
    have hΦg_cd : ContDiff ℝ 2 (sliceEnergy q L g) :=
      sliceEnergy_contDiff L hq0 hq1 hLslice hg
    have hTeven_g : ∀ p : Vec 13, sliceEnergy q L g (T p) = sliceEnergy q L g p := by
      intro p
      unfold sliceEnergy
      exact energy_slice_even hq0.le g L T hLT p
    have hgrad : fderiv ℝ (sliceEnergy q L g) p.2 = 0 :=
      sliceEnergy_fderiv_eq_zero_of_stationary hq0 hq1 hLslice hg hXrepr hXconf hstat
    have hpa_norm' : ‖p.2‖ < ρ0 / (2 * (‖T.toContinuousLinearMap‖ + 1)) := by
      simpa [ρcrit] using hpa_norm
    have hPm : PmLin T p.2 = 0 :=
      local_critical_odd_zero_of_near T hT (sliceEnergy q L g) hΦg_cd hTeven_g
        hρ0pos hc'pos hnear_g p.2 hpa_norm' hgrad
    have hTa : T p.2 = p.2 := fixed_of_PmLin_zero hT hPm
    have hhalf := halfTurn_symmetry_of_T_fixed hq0.le hLT hTa hXrepr
    exact ⟨hhalf, hC2v X hXconf hdist_C2v⟩
  · have hPmzero : ∀ p : Vec 13, PmLin T p = 0 := by
      intro p
      by_contra hp
      exact hne ⟨⟨PmLin T p, Pm_mem T hT p⟩, fun h => hp (congrArg Subtype.val h)⟩
    obtain ⟨rchart, δchart, hrchartpos, hrchartle, hδchartpos, hchart⟩ :=
      local_chart_small (n := 8) (X := X0) (L := L)
        hX0conf hX0full hLinj hLslice (1 : ℝ) zero_lt_one
    let δ : ℝ := min δchart δC2v
    have hδpos : 0 < δ := lt_min hδchartpos hδC2vpos
    refine ⟨δ, hδpos, ?_⟩
    intro g hg hgclose X hXconf hXdist hstat
    have hδchart_le : δ ≤ δchart := min_le_left _ _
    have hδC2v_le : δ ≤ δC2v := min_le_right _ _
    have hdist_chart : dist X X0 < δchart := lt_of_lt_of_le hXdist hδchart_le
    have hdist_C2v : dist X X0 < δC2v := lt_of_lt_of_le hXdist hδC2v_le
    obtain ⟨p, hp_good, hp_unique⟩ := hchart X hXconf (by simpa [dist_comm] using hdist_chart)
    have hXrepr : ∀ i : Fin 8, X i = p.1 (sliceMap q L p.2 i) := by
      intro i
      have h := hp_good.2.2 i
      simpa [sliceMap] using h
    have hTa : T p.2 = p.2 := fixed_of_PmLin_zero hT (hPmzero p.2)
    have hhalf := halfTurn_symmetry_of_T_fixed hq0.le hLT hTa hXrepr
    exact ⟨hhalf, hC2v X hXconf hdist_C2v⟩

end Sphere.Proofs
