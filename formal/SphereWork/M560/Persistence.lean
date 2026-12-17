import SphereWork.M560.Joint
import SphereWork.M560.Slice
import SphereWork.M560.Outer

noncomputable section
open scoped Topology BigOperators RealInnerProductSpace
open Filter Set
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

private lemma dot_lt_one {n : ℕ} {X : Points n} (hx : Configuration X) {i j : Fin n} (hij : i<j) :
    ⟪X i,X j⟫<1 := by
  have h := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.1.ne hij.ne)))
  rw [norm_sub_sq_real,hx.2 i,hx.2 j] at h;linarith

lemma mixed_energy_lim (s : ℝ) {p η : ℕ → ℝ} {X : ℕ → Points 8} {B : Points 8}
    (hp : Tendsto p atTop (𝓝 0)) (he : Tendsto η atTop (𝓝 0))
    (hX : Tendsto X atTop (𝓝 B)) (hB : Configuration B) :
    Tendsto (fun n => Energy (dot (mixed s (p n) (η n))) (X n)) atTop (𝓝 (Energy (dot (rieszNormal 0)) B)) := by
  unfold Energy dot
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j hj
  have comp (a : Fin 8) : Tendsto (fun n => X n a) atTop (𝓝 (B a)) :=
    (continuous_apply a).continuousAt.tendsto.comp hX
  have hA : Tendsto (fun n => ⟪X n i,X n j⟫) atTop (𝓝 ⟪B i,B j⟫) := (comp i).inner (comp j)
  have hab := dot_lt_one hB (Finset.mem_filter.mp hj).2
  have hNorm := (normalized_continuous_at 0 _ hab).tendsto.comp (hp.prodMk_nhds hA)
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds (x:=s) |>.mul hA)
  simpa [mixed,expPot,Function.comp_def] using hNorm.add (he.mul hExp)

lemma mixed_global_lower (s : ℝ) {p η : ℝ} (hp : 0≤p) (he : 0≤η) {Y : Points 8} (hy : Configuration Y) :
    Energy (dot (rieszNormal 0)) Y ≤ Energy (dot (mixed s p η)) Y := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  simpa [dot,rieszNormal] using (mixed_lower (s:=s) (dot_lt_one hy (Finset.mem_filter.mp hj).2) hp he)

lemma no_improvers (s : ℝ) {p η : ℕ → ℝ} {X Y : ℕ → Points 8} {B : Points 8}
    (hp : Tendsto p atTop (𝓝 0)) (he : Tendsto η atTop (𝓝 0))
    (hpnon : ∀ n, 0≤p n) (henon : ∀ n, 0≤η n)
    (hX : ∀ n, Configuration (X n)) (hY : ∀ n, Configuration (Y n))
    (hxlim : Tendsto X atTop (𝓝 B)) (hB : UniqueMin (rieszNormal 0) B)
    (hS : ∀ n, Stationary (mixed s (p n) (η n)) (X n)) (hP : Nondegenerate (rieszNormal 0) B)
    (hbad : ∀ n, Energy (dot (mixed s (p n) (η n))) (Y n) < Energy (dot (mixed s (p n) (η n))) (X n)) : False := by
  have helim := mixed_energy_lim s hp he hxlim hB.1.1
  have hdlim : Tendsto (fun n => dist (shape (Y n)) (shape B)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := log_outer_gap hB ε hε
    have hev := helim (Iio_mem_nhds (lt_add_of_pos_right (Energy (dot (rieszNormal 0)) B) hδ))
    filter_upwards [hev] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    by_contra! h
    have hg := hh (Y n) (hY n) h
    have hl := mixed_global_lower s (hpnon n) (henon n) (hY n)
    exact (lt_of_lt_of_le (lt_of_le_of_lt hl (hbad n)) (le_of_lt hn)).not_ge hg
  have hBX : Tendsto (fun n => dist (shape B) (shape (X n))) atTop (𝓝 0) := by
    have hh := tendsto_const_nhds (x:=shape B) |>.dist (shapeLip.continuous.continuousAt.tendsto.comp hxlim)
    simpa using hh
  have hd : Tendsto (fun n => dist (shape (Y n)) (shape (X n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (shape B) _)
    simpa using hdlim.add hBX
  exact no_close_improvers hX hY hS hP hxlim hd (fun hφ hr hu =>
    q_lim s (hp.comp hφ.tendsto_atTop) (he.comp hφ.tendsto_atTop) hr
      (hxlim.comp hφ.tendsto_atTop) hu hB.1.1 (fun _ => hpnon _)) hbad

end Sphere.Work.M560
