import SphereWork.M560.Curvature
import Mathlib.Topology.Algebra.Order.Field

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

lemma gR_lim {p x : ℕ → ℝ} {a b : ℝ} (hp : Tendsto p atTop (𝓝 a)) (hx : Tendsto x atTop (𝓝 b))
    (hb : b<1) : Tendsto (fun n => gR (p n) (x n)) atTop (𝓝 (gR a b)) :=
  (tendsto_const_nhds.sub hx).rpow (hp.neg.sub tendsto_const_nhds) (Or.inl (sub_pos.mpr hb).ne')

lemma slope_lim (s : ℝ) {p η x : ℕ → ℝ} {b : ℝ} (hp : Tendsto p atTop (𝓝 0))
    (he : Tendsto η atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 b)) (hb : b<1) :
    Tendsto (fun n => slopeM s (p n) (η n) (x n)) atTop (𝓝 (gR 0 b)) := by
  have h := (gR_lim hp hx hb).add (he.mul (tendsto_const_nhds (x:=s) |>.mul
        (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds (x:=s) |>.mul hx))))
  simpa [slopeM,expPot] using h

lemma curve_lim (s : ℝ) {p η x : ℕ → ℝ} {b : ℝ} (hp : Tendsto p atTop (𝓝 0))
    (he : Tendsto η atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 b)) (hb : b<1) :
    Tendsto (fun n => curveM s (p n) (η n) (x n)) atTop (𝓝 (curveM s 0 0 b)) := by
  unfold curveM expPot
  exact ((tendsto_const_nhds.add hp).mul ((tendsto_const_nhds.sub hx).rpow
    (hp.neg.sub tendsto_const_nhds) (Or.inl (sub_pos.mpr hb).ne'))).add
      (he.mul (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hx))))

lemma rem_lim (s : ℝ) {p η x y : ℕ → ℝ} {b : ℝ} (hp : Tendsto p atTop (𝓝 0))
    (he : Tendsto η atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 b)) (hy : Tendsto y atTop (𝓝 b))
    (hpnon : ∀ n, 0≤p n) (hb : b<1) :
    Tendsto (fun n => rem2 (mixed s (p n) (η n)) (x n) (y n)) atTop (𝓝 (curveM s 0 0 b/2)) := by
  classical
  let f := fun n => mixed s (p n) (η n)
  have ex (n : ℕ) : ∃ a ∈ uIcc (x n) (y n),
      (x n<1 ∧ y n<1 → rem2 (f n) (x n) (y n)=curveM s (p n) (η n) a/2) := by
    by_cases hn : x n<1 ∧ y n<1
    · obtain ⟨a,ha,heq⟩ := rem2_sample (mixed_smooth s (p n) (η n)) hn.1 hn.2
      exact ⟨a,ha,fun _ => heq.trans (by rw [mixed_second s _ (hpnon n) (lt_of_le_of_lt ha.2 (max_lt hn.1 hn.2))])⟩
    · exact ⟨x n,left_mem_uIcc,fun h => (hn h).elim⟩
  choose z hz hr using ex
  have hzlim : Tendsto z atTop (𝓝 b) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ (fun n => (hz n).1) (fun n => (hz n).2)
    · simpa using hx.min hy
    · simpa using hx.max hy
  apply (Filter.Tendsto.congr' (f₁:=fun n => curveM s (p n) (η n) (z n)/2) ?_ ((curve_lim s hp he hzlim hb).div_const 2))
  filter_upwards [hx (Iio_mem_nhds hb),hy (Iio_mem_nhds hb)] with n h1 h2 using (hr n ⟨h1,h2⟩).symm

lemma q_lim (s : ℝ) {p η r : ℕ → ℝ} {X u : ℕ → Points 8} {B w : Points 8}
    (hp : Tendsto p atTop (𝓝 0)) (he : Tendsto η atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hX : Tendsto X atTop (𝓝 B)) (hu : Tendsto u atTop (𝓝 w)) (hB : Configuration B)
    (hpnon : ∀ n, 0≤p n) :
    Tendsto (fun n => Qenergy (mixed s (p n) (η n)) (X n) (r n,u n)) atTop (𝓝 (secondVar (rieszNormal 0) B w)) := by
  have hfun : mixed s 0 0 = rieszNormal 0 := by funext t; simp [mixed]
  unfold Qenergy secondVar
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j hj
  have comp (a : Fin 8) : Tendsto (fun n => X n a) atTop (𝓝 (B a)) :=
    (continuous_apply a).continuousAt.tendsto.comp hX
  have vel (a : Fin 8) : Tendsto (fun n => u n a) atTop (𝓝 (w a)) :=
    (continuous_apply a).continuousAt.tendsto.comp hu
  have ha : ⟪B i,B j⟫<1 := by
    have h := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hB.1.ne (Finset.mem_filter.mp hj).2.ne)))
    rw [norm_sub_sq_real,hB.2 i,hB.2 j] at h;linarith
  have hA : Tendsto (fun n => ⟪X n i,X n j⟫) atTop (𝓝 ⟪B i,B j⟫) := (comp i).inner (comp j)
  have hV : Tendsto (fun n => ⟪u n i,u n j⟫) atTop (𝓝 ⟪w i,w j⟫) := (vel i).inner (vel j)
  have hD : Tendsto (fun n => edgeSloped (X n) (u n) (r n) i j) atTop (𝓝 (edgeD B w i j)) := by
    simpa [edgeSloped, edgeD] using (((vel i).inner (comp j)).add ((comp i).inner (vel j))).add (hr.mul hV)
  have hY := hA.add (hr.mul hD)
  simp only [zero_mul,add_zero] at hY
  have hRem := rem_lim s hp he hA hY hpnon ha
  have hDeriv0 : deriv (rieszNormal 0) ⟪B i,B j⟫ = gR 0 ⟪B i,B j⟫ :=
    (rieszNormal_hasDerivAt (le_refl _) ha).deriv
  have hCurv := mixed_second s 0 (le_refl (0:ℝ)) ha
  rw [hfun] at hCurv
  have hDer : Tendsto (fun n => deriv (mixed s (p n) (η n)) ⟪X n i,X n j⟫) atTop (𝓝 (gR 0 ⟪B i,B j⟫)) := by
    apply (slope_lim s hp he hA ha).congr'
    filter_upwards [hA (Iio_mem_nhds ha)] with n hn using ((mixed_deriv s _ (hpnon n) hn).deriv).symm
  have hh := ((tendsto_const_nhds (x:=(2:ℝ))).mul hRem |>.mul (hD.pow 2)).add
    (hDer.mul ((tendsto_const_nhds (x:=(2:ℝ))).mul hV |>.sub
      (hA.mul (((vel i).norm.pow 2).add ((vel j).norm.pow 2)))))
  rw [hDeriv0,hCurv]
  simpa only [show 2*(curveM s 0 0 ⟪B i,B j⟫/2)=curveM s 0 0 ⟪B i,B j⟫ by ring] using hh

end Sphere.Work.M560
