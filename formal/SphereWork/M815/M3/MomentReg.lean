import SphereWork.M815.M3.LocalUnique
import SphereWork.M815.Glue

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks
open Sphere.Work.M815

namespace Sphere.Work.M815.M3

/-! ## The penalty data as a `momentReg` instance -/

def Dvec (a b : ℝ) : Vec 5 := ![a, a, b, b, b]

def bseq (a b : ℕ → ℝ) : ℕ → ℝ := fun j => Real.sqrt (min (a j) (b j))

def zeroT : MC → Vec 0 := fun _ => 0

lemma tendsto_min_atTop {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) :
    Tendsto (fun j => min (a j) (b j)) atTop atTop := by
  rw [tendsto_atTop_atTop] at *
  intro r
  obtain ⟨Na, hNa⟩ := ha r
  obtain ⟨Nb, hNb⟩ := hb r
  refine ⟨max Na Nb, fun n hn => ?_⟩
  exact le_min (hNa n (le_of_max_le_left hn)) (hNb n (le_of_max_le_right hn))

lemma tendsto_sqrt_atTop : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro r
  refine ⟨max 0 (r ^ 2), fun x hx => ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_left 0 (r ^ 2)) hx
  have hr2 : r ^ 2 ≤ x := le_trans (le_max_right 0 (r ^ 2)) hx
  by_cases hr : r ≤ 0
  · exact le_trans hr (Real.sqrt_nonneg x)
  · push Not at hr
    rw [Real.le_sqrt hr.le hx0]
    nlinarith

lemma tendsto_bseq_atTop {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) :
    Tendsto (bseq a b) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_min_atTop ha hb)

lemma tendsto_one_div_sqrt_atTop :
    Tendsto (fun x : ℝ => 1 / Real.sqrt x) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  refine h.congr fun x => ?_
  simp [one_div]

lemma tendsto_sqrt_min_div_left {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) (hapos : ∀ n, 0 < a n) (hbpos : ∀ n, 0 < b n) :
    Tendsto (fun n => Real.sqrt (min (a n) (b n)) / a n) atTop (𝓝 0) := by
  have hm := tendsto_min_atTop ha hb
  have hmpos : ∀ n, 0 < min (a n) (b n) := fun n => lt_min (hapos n) (hbpos n)
  have hbound : Tendsto (fun n => 1 / Real.sqrt (min (a n) (b n))) atTop (𝓝 0) :=
    tendsto_one_div_sqrt_atTop.comp hm
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (Real.sqrt_nonneg _) (hapos n).le) ?_ hbound
  filter_upwards with n
  have hmle : min (a n) (b n) ≤ a n := min_le_left _ _
  have ha0 := hapos n
  have hm0 := hmpos n
  have hsq : Real.sqrt (min (a n) (b n)) * Real.sqrt (min (a n) (b n)) = min (a n) (b n) :=
    Real.mul_self_sqrt hm0.le
  have hs0 : 0 < Real.sqrt (min (a n) (b n)) := Real.sqrt_pos.mpr hm0
  rw [div_le_div_iff₀ ha0 hs0]
  nlinarith [hsq, hmle, hs0]

lemma tendsto_sqrt_min_div_right {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) (hapos : ∀ n, 0 < a n) (hbpos : ∀ n, 0 < b n) :
    Tendsto (fun n => Real.sqrt (min (a n) (b n)) / b n) atTop (𝓝 0) := by
  have hm := tendsto_min_atTop ha hb
  have hmpos : ∀ n, 0 < min (a n) (b n) := fun n => lt_min (hapos n) (hbpos n)
  have hbound : Tendsto (fun n => 1 / Real.sqrt (min (a n) (b n))) atTop (𝓝 0) :=
    tendsto_one_div_sqrt_atTop.comp hm
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (Real.sqrt_nonneg _) (hbpos n).le) ?_ hbound
  filter_upwards with n
  have hmle : min (a n) (b n) ≤ b n := min_le_right _ _
  have hb0 := hbpos n
  have hm0 := hmpos n
  have hsq : Real.sqrt (min (a n) (b n)) * Real.sqrt (min (a n) (b n)) = min (a n) (b n) :=
    Real.mul_self_sqrt hm0.le
  have hs0 : 0 < Real.sqrt (min (a n) (b n)) := Real.sqrt_pos.mpr hm0
  rw [div_le_div_iff₀ hb0 hs0]
  nlinarith [hsq, hmle, hs0]

lemma momentReg_m815 (hM814 : M814) {k : ℕ} (hk : 0 < k) (c : ℝ)
    (w lam : Fin k → ℝ) (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hapos : ∀ n, 0 < a n) (hbpos : ∀ n, 0 < b n) :
    momentReg (fun n => Dvec (a n) (b n)) (bseq a b) zeroT
      (fun _ => Pz (extF c w lam)) (Pz (extF c w lam)) := by
  have hFcont : ContDiff ℝ 3 (extF c w lam) := extF_contDiff3 c w lam
  have hFpos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < iteratedDeriv 3 (extF c w lam) t :=
    fun t _ => iteratedDeriv_extF_pos hk c w lam hw hlam 3 (by norm_num) t
  refine ⟨tendsto_bseq_atTop ha hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro n
      fin_cases i <;> simp [Dvec, hapos n, hbpos n]
    · fin_cases i
      · simpa [Dvec, bseq] using tendsto_sqrt_min_div_left ha hb hapos hbpos
      · simpa [Dvec, bseq] using tendsto_sqrt_min_div_left ha hb hapos hbpos
      · simpa [Dvec, bseq] using tendsto_sqrt_min_div_right ha hb hapos hbpos
      · simpa [Dvec, bseq] using tendsto_sqrt_min_div_right ha hb hapos hbpos
      · simpa [Dvec, bseq] using tendsto_sqrt_min_div_right ha hb hapos hbpos
  · exact contDiffAt_const
  · filter_upwards with y
    rfl
  · intro w _
    funext i
    fin_cases i
  · exact contDiffAt_Pz (extF c w lam) hFcont
  · intro y
    exact fderiv_Pz_free (extF c w lam) hFcont y
  · intro y hy
    exact hessAt_Pz_free hM814 (extF c w lam) hFcont hFpos hy
  · obtain ⟨u, hu, hcont⟩ := (contDiffAt_Pz (extF c w lam) hFcont).contDiffOn
      (le_refl (2 : WithTop ℕ∞)) (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu
    exact ⟨r, hr, fun j => by simpa using hcont.mono hball⟩
  · intro z hz
    constructor
    · have hcont : ContinuousAt (fderiv ℝ (Pz (extF c w lam))) 0 :=
        (contDiffAt_Pz (extF c w lam) hFcont).continuousAt_fderiv (by norm_num)
      exact hcont.tendsto.comp hz
    · have hf1 : ContDiffAt ℝ 1 (fderiv ℝ (Pz (extF c w lam))) 0 :=
        (contDiffAt_Pz (extF c w lam) hFcont).fderiv_right (by norm_num)
      have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ (Pz (extF c w lam)))) 0 :=
        hf1.continuousAt_fderiv (by norm_num)
      exact hcont.tendsto.comp hz

end Sphere.Work.M815.M3
