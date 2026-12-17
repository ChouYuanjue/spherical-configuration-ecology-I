import SphereWork.M571.Ring
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

def defect (X : Points 8) (q : ℝ) := ∑ i : Fin 2, defSum q (ringShift X i)
def dev (X : Points 8) (u : E) := ∑ i : Fin 2, ringDev (ringShift X i) u

lemma atom_nonneg {q : ℝ} {X : Points 8} (hm : MaxLe X q) (i : Fin 2) (j : Fin 4) :
    0≤deficit q (ringShift X i) j := by
  have d {a b : Fin 8} (h:a≠b) : ⟪X a,X b⟫≤q := by
    rcases lt_or_gt_of_ne h with h | h
    · exact hm a b h
    · rw [real_inner_comm];exact hm b a h
  apply sub_nonneg.mpr; apply d
  fin_cases i <;> fin_cases j <;> decide

lemma deficit_nonneg {q : ℝ} {X : Points 8} (hm : MaxLe X q) : 0≤defect X q :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => atom_nonneg hm i j
lemma ring_dev_nonnegative (R : Points 4) (u : E) : 0≤ringDev R u := by unfold ringDev; positivity

lemma moment_gap (h570 : M570) {X : Points 8} {ε h : ℝ} {u : E}
    (hε : 0<ε) (hε1 : ε≤1/2) (hx : centerCap (1/3-ε) X) (hu : ‖u‖=1)
    (hsum : (∑ j,ringShift X 0 j)=(4*h) • u)
    (hm : moment X 2 ≤ 20/3 + boundZ (1/3-ε) + ε^3) :
    defect X (1/3-ε) < dev X u ∧ refFrameError X u (1/3-ε) < 24*ε*dev X u := by
  have hz := (h570 X (1/3-ε) h u hx.1.2 hx.2.1 hu hsum).2
  change moment X 2 - (20/3 +48*(1/3-(1/3-ε))^2) =
    refFrameError X u (1/3-ε)/2+12*(1/3-(1/3-ε))*(defect X (1/3-ε)-dev X u) at hz
  rw [show 1/3-(1/3-ε)=ε by ring] at hz
  have poly : 20/3+boundZ (1/3-ε)+ε^3 < 20/3 +48*ε^2 := by
    unfold boundZ
    have h : 0 < ε^3*(143-108*ε) := mul_pos (pow_pos hε 3) (by linarith)
    nlinarith only [h]
  have g := hm.trans_lt poly
  have hD : 0≤refFrameError X u (1/3-ε) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hs := deficit_nonneg hx.2.2
  constructor
  · by_contra! h
    nlinarith only [hD,hz,g,mul_nonneg hε.le (sub_nonneg.mpr h)]
  · nlinarith only [hz,g,mul_nonneg hε.le hs]

lemma def_dev_ratio {s Q : ℕ → ℝ} (hQ : Tendsto Q atTop (𝓝 0))
    (hs : ∀ n,0≤s n) (h : ∀ n,s n<Q n) :
    Tendsto (fun n => s n / Real.sqrt (Q n)) atTop (𝓝 0) := by
  have root := Real.continuous_sqrt.continuousAt.tendsto.comp hQ
  rw [Real.sqrt_zero] at root
  refine squeeze_zero (fun n => div_nonneg (hs n) (Real.sqrt_nonneg _)) (fun n => ?_) root
  have hp := lt_of_le_of_lt (hs n) (h n)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  change s n ≤ Real.sqrt (Q n)*Real.sqrt (Q n)
  rw [←sq,Real.sq_sqrt hp.le];exact (h n).le

lemma frame_ratio {D Q e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ n,0≤D n) (hQ : ∀ n,0<Q n) (hh : ∀ n,D n<24*e n*Q n) :
    Tendsto (fun n => Real.sqrt (D n) / Real.sqrt (Q n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => D n/Q n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (hd n) (hQ n).le)
      (fun n => (div_le_iff₀ (hQ n)).mpr (hh n).le)
    simpa using (tendsto_const_nhds (x:=(24:ℝ))).mul he
  simpa [Function.comp_def,Real.sqrt_div (hd _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hlim

end Sphere.Work.M571
