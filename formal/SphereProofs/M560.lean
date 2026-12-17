import SphereTasks.Part2
import SphereTasks.Part5
import SphereWork.M560.Height
import SphereWork.M560.Persistence

noncomputable section
open Filter Set
open scoped Topology
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

private lemma C_antiprism : Continuous (fun h : ℝ => antiprism h) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [antiprism,polar,xyz] <;> fun_prop

private lemma C_expSlope (s : ℝ) : Continuous (fun h => angSlope (fun t => s*expPot s t) h) := by
  unfold angSlope c₁ c₂ c₃ c₄ expPot;fun_prop

private lemma Dlim {p h : ℕ → ℝ} {q : ℝ} (hp:Tendsto p atTop (𝓝 0))
    (hh:Tendsto h atTop (𝓝 q)) (hq:q∈Ioo (0:ℝ) 1) :
    Tendsto (fun n => D₀ (p n) (h n)) atTop (𝓝 (D₀ 0 q)) := by
  obtain ⟨ha,hb,hc,hd⟩ := c_lt_one hq.1.le hq.2
  have a : Continuous c₁ := by unfold c₁;fun_prop
  have b : Continuous c₂ := by unfold c₂;fun_prop
  have c : Continuous c₃ := by unfold c₃;fun_prop
  have d : Continuous c₄ := by unfold c₄;fun_prop
  exact ((gR_lim hp (a.continuousAt.tendsto.comp hh) ha |>.add (gR_lim hp (b.continuousAt.tendsto.comp hh) hb)).sub
    (tendsto_const_nhds.mul (gR_lim hp (c.continuousAt.tendsto.comp hh) hc))).sub
    (tendsto_const_nhds.mul (gR_lim hp (d.continuousAt.tendsto.comp hh) hd))

lemma extension (h556 : M556) (h558 : M558) (h559 : M559) : M560 := by
  classical
  obtain ⟨hg0,hglog,hlog⟩ := orderBounds
  obtain ⟨s,hs,hneg⟩ := exp_witness h556
  obtain ⟨H,hH0,hHc,hHl,hHm⟩ := h558
  have h558' : M558 := ⟨H,hH0,hHc,hHl,hHm⟩
  let B := antiprism logHeight
  let G := fun h => angSlope (fun t => s*expPot s t) h
  have hG : Continuous G := C_expSlope s
  have hbase := hHm 0 le_rfl
  rw [hH0] at hbase
  have hbaseD := min_slope_zero le_rfl hbase.1 hbase.2.1
  have hnb : ∀ᶠ h : ℝ in 𝓝 logHeight, G h < 0 := hG.continuousAt (Iio_mem_nhds hneg)
  obtain ⟨δ,hδ,hδG⟩ := Metric.eventually_nhds_iff.mp hnb
  by_contra hn
  change ¬(∃ ε : ℝ, 0<ε ∧ ∀ h ∈ Ioo codeQ (logHeight+ε), Realizable (antiprism h)) at hn
  push Not at hn
  let p := fun n : ℕ => (1:ℝ)/(n+1)
  have hp (n : ℕ) : 0 < p n := by dsimp [p];positivity
  have hp0 : Tendsto p atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let e := fun n => min (p n) (min δ (1-logHeight))
  have hep n : 0<e n := lt_min (hp n) (lt_min hδ (sub_pos.mpr hbase.1.2))
  choose h hh hnR using fun n : ℕ => hn (e n) (hep n)
  have hlow n : logHeight ≤ h n := le_of_not_gt fun he => hnR n (below_log h558' ⟨(hh n).1,he⟩)
  have hbound (n : ℕ) : h n - logHeight < e n := by linarith only [(hh n).2]
  have he1 n : e n ≤ 1-logHeight := (min_le_right _ _).trans (min_le_right _ _)
  have hed n : e n ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have heP n : e n ≤ p n := min_le_left _ _
  have hb (n : ℕ) : h n ∈ Ioo (0:ℝ) 1 := ⟨hg0.trans (hh n).1, by linarith only [hbound n,he1 n]⟩
  have hsG (n : ℕ) : G (h n)<0 := hδG (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hlow n))]; exact (hbound n).trans_le (hed n))
  have hlim : Tendsto h atTop (𝓝 logHeight) := by
    have hub : ∀ n, h n ≤ logHeight + p n := fun n => by linarith only [hbound n,heP n]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ hlow hub
    simpa using (tendsto_const_nhds (x:=logHeight)).add hp0
  let η := fun n => tilt s (p n) (h n)
  have het n : 0<η n := tilt_positive hHc hHl hHm (hb n) (hh n).1 (hnR n) (hp n) (hsG n)
  have helim : Tendsto η atTop (𝓝 0) := by
    have ha := (Dlim hp0 hlim hbase.1).neg.div (hG.continuousAt.tendsto.comp hlim) (ne_of_lt hneg)
    change Tendsto (fun n => -D₀ (p n) (h n) / G (h n)) atTop (𝓝 (-D₀ 0 logHeight / G logHeight)) at ha
    rw [hbaseD,neg_zero,zero_div] at ha
    exact ha
  let X := fun n => antiprism (h n)
  have hXlim : Tendsto X atTop (𝓝 B) := C_antiprism.continuousAt.tendsto.comp hlim
  have hX (n : ℕ) : Configuration (X n) := antiprism_config (hb n).1 (hb n).2
  have hS n : Stationary (mixed s (p n) (η n)) (X n) := tilt_stationary (hb n) (hp n).le (hsG n).ne
  have bad (n : ℕ) : ∃ Y : Points 8, Configuration Y ∧ Energy (dot (mixed s (p n) (η n))) Y < Energy (dot (mixed s (p n) (η n))) (X n) := by
    by_contra! h
    exact hnR n (mixed_min_realizable hs (hp n) (het n) ⟨hX n,h⟩)
  choose Y hY hbad using bad
  exact no_improvers s hp0 helim (fun n => (hp n).le) (fun n => (het n).le)
    hX hY hXlim hbase.2 hS h559 hbad

end Sphere.Work.M560
namespace Sphere.Proofs
open Sphere.Tasks
theorem verifiedM560 (hM201 : M201) (hM556 : M556) (hM558 : M558) (hM559 : M559) : M560 :=
  Sphere.Work.M560.extension hM556 hM558 hM559
end Sphere.Proofs
