import SphereTasks.Part1A
import SphereTasks.Part5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace Topology

namespace M552Work

private lemma configOfCap {X : Points 8} {M : ℝ} (hu : UnitPoints X)
    (hmax : MaxLe X M) (hM : M < 1) : Configuration X := by
  have sep (i j : Fin 8) (lt : i < j) (eq : X i = X j) : False := by
    have h := (hmax i j lt).trans_lt hM
    rw [eq, real_inner_self_eq_norm_sq, hu j, one_pow] at h
    exact lt_irrefl _ h
  refine ⟨fun i j he => ?_, hu⟩
  exact le_antisymm (le_of_not_gt fun h => sep j i h he.symm)
    (le_of_not_gt fun h => sep i j h he)

private lemma codeLt : codeQ < 1 := by
  unfold codeQ
  apply (div_lt_iff₀ (by positivity)).mpr
  have h : 0 < Real.sqrt 2 := by positivity
  linarith

set_option maxHeartbeats 1600000 in
/-- An explicit feasible competitor, without presupposing that a limiting minimum exists. -/
private lemma feasible : ∃ X : Points 8, Configuration X ∧ MaxLe X codeQ := by
  let q := codeQ
  let z := Real.sqrt q
  let r := Real.sqrt (1-q)
  let d := r * (Real.sqrt 2 / 2)
  let X : Points 8 := ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]
  have hq : 0 < q := by unfold q codeQ; positivity
  have hu : q < 1 := codeLt
  have hz : z^2 = q := Real.sq_sqrt hq.le
  have hr : r^2 = 1-q := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have hd : 2*d^2 = 1-q := by
    unfold d
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hr]
    ring
  have hc : r * d = 2*q := by
    calc
      _ = r^2 * (Real.sqrt 2 / 2) := by unfold d; ring
      _ = 2*q := by
        rw [hr]
        unfold q codeQ
        field_simp
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have dot3 (x y : E) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hunit : UnitPoints X := by
    intro i
    have hs : ‖X i‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, dot3]
      fin_cases i <;> simp [X, xyz] <;> nlinarith only [hz, hr, hd]
    nlinarith [norm_nonneg (X i)]
  have hmax : MaxLe X q := by
    intro i j hij
    rw [dot3]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide)
            | (simp [X, xyz]; nlinarith only [hz, hr, hd, hc, hq, hu])
  exact ⟨X, configOfCap hunit hmax hu, hmax⟩

private abbrev Pair8 := Σ i : Fin 8, {j : Fin 8 // i < j}

private lemma energyContinuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun X : Points 8 => Energy (dot f) X) := by
  unfold Energy dot
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hf.comp ((continuous_apply i).inner (continuous_apply j))

private lemma compactConfigs : IsCompact (closure {X : Points 8 | Configuration X}) := by
  apply (isCompact_closedBall (0 : Points 8) 1).closure_of_subset
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hX.2 i).le

set_option maxHeartbeats 450000 in
/-- Pass to the closure of the actual configuration space. This avoids assuming
that a minimizer over distinct points already minimizes over arbitrary tuples. -/
private lemma capOfLimit (hM507 : M507) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hq : codeQ ≤ M) (hm : M < 1) {H : ℕ → ℝ} (ht : Tendsto H atTop atTop)
    {X : ℕ → Points 8} (hmin : ∀ n, Minimum (dot (cappedPot f M 1 (H n))) (X n))
    {Y : Points 8} (lim : Tendsto X atTop (𝓝 Y)) : capMin f M Y := by
  classical
  let S := {Z : Points 8 | Configuration Z}
  let d := Module.finrank ℝ (Points 8)
  let e : Points 8 ≃L[ℝ] Vec d := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_pi, Fintype.card_fin])
  let k := Fintype.card Pair8
  let b : Fin k ≃ Pair8 := (Fintype.equivFin Pair8).symm
  let g := fun u : Vec d => Energy (dot f) (e.symm u)
  let a := fun (i : Fin k) (u : Vec d) =>
    ⟪e.symm u (b i).1, e.symm u (b i).2.val⟫ - M
  let K := e '' closure S
  have inK (Z : Points 8) (hZ : Configuration Z) : e Z ∈ K :=
    Set.mem_image_of_mem e (subset_closure (show Z ∈ S from hZ))
  have ga (Z : Points 8) : g (e Z) = Energy (dot f) Z := by simp only [g, e.symm_apply_apply]
  have aa (Z : Points 8) : (∀ i, a i (e Z) ≤ 0) ↔ MaxLe Z M := by
    simp only [a, e.symm_apply_apply, sub_nonpos]
    constructor
    · intro h i j hij
      obtain ⟨l,hl⟩ := b.surjective ⟨i,j,hij⟩
      have hh := h l
      rw [hl] at hh
      exact hh
    · exact fun h i => h (b i).1 _ (b i).2.property
  have pen (Z : Points 8) (t : ℝ) :
      highPenalty g a 1 t (e Z) = Energy (dot (cappedPot f M 1 t)) Z := by
    unfold highPenalty
    rw [ga]
    let u (p : Pair8) := Real.exp (t * (⟪Z p.1,Z p.2.val⟫ - M))
    have he : (∑ i, Real.exp (t * a i (e Z))) = ∑ p, u p := by
      refine Fintype.sum_equiv b _ _ fun i => ?_
      simp only [a, e.symm_apply_apply, u]
    rw [he, Fintype.sum_sigma]
    simp only [Energy, dot, cappedPot, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_subtype _ (p := fun j : Fin 8 => i < j) (by simp)]
  have point : ∃ z ∈ K, ∀ i, a i z ≤ 0 := by
    obtain ⟨Z, hc, hz⟩ := feasible
    exact ⟨e Z, inK Z hc, (aa Z).mpr (fun i j hij => (hz i j hij).trans hq)⟩
  have ca (i : Fin k) : ContinuousOn (a i) K := by
    apply Continuous.continuousOn
    have cc (j : Fin 8) : Continuous (fun u : Vec d => e.symm u j) :=
      (continuous_apply j).comp e.symm.continuous
    exact ((cc (b i).1).inner (cc (b i).2.val)).sub continuous_const
  have cg : Continuous g := (energyContinuous hf).comp e.symm.continuous
  have opt (n : ℕ) : e (X n) ∈ K ∧ ∀ z ∈ K,
      highPenalty g a 1 (H n) (e (X n)) ≤ highPenalty g a 1 (H n) z := by
    refine ⟨inK _ (hmin n).1, ?_⟩
    rintro _ ⟨Z,hZ,rfl⟩
    rw [pen, pen]
    have cp : Continuous (cappedPot f M 1 (H n)) :=
      hf.add (continuous_const.mul (continuous_const.mul
        (continuous_id.sub continuous_const)).rexp)
    exact (isClosed_le continuous_const (energyContinuous cp)).closure_subset_iff.mpr
      (show S ⊆ {W | Energy (dot (cappedPot f M 1 (H n))) (X n) ≤
        Energy (dot (cappedPot f M 1 (H n))) W} from fun W hW => (hmin n).2 W hW) hZ
  obtain ⟨_, hfeas, hbest⟩ := hM507 d k K g a 1 H (fun n => e (X n)) (e Y)
    (compactConfigs.image e.continuous) cg.continuousOn.lowerSemicontinuousOn ca point
    zero_lt_one ht opt ((e.continuous.tendsto Y).comp lim)
  have un : UnitPoints Y := by
    intro i
    have hc : IsClosed {Z : Points 8 | ‖Z i‖ = 1} :=
      isClosed_eq (continuous_apply i).norm continuous_const
    exact hc.mem_of_tendsto lim (Eventually.of_forall fun n => (hmin n).1.2 i)
  have mx := (aa Y).mp hfeas
  refine ⟨configOfCap un mx hm, mx, ?_⟩
  intro Z hZ hz
  simpa only [ga] using hbest (e Z) (inK Z hZ) ((aa Z).mpr hz)

/-- Compactness makes the sequential assertion uniform in the choice of minimizer. -/
private lemma near (hM507 : M507) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hq : codeQ ≤ M) (hm : M < 1) {T : Points 8}
    (uniq : ∀ Z : Points 8, capMin f M Z → shape Z = shape T)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ H in atTop, ∀ Z : Points 8, Minimum (dot (cappedPot f M 1 H)) Z →
      dist (shape Z) (shape T) < r := by
  by_contra bad
  have seq (n : ℕ) : ∃ H : ℝ, ∃ X : Points 8, n ≤ H ∧
      Minimum (dot (cappedPot f M 1 H)) X ∧ ¬ dist (shape X) (shape T) < r := by
    obtain ⟨H, hn, h⟩ := frequently_atTop.mp (not_eventually.mp bad) (n : ℝ)
    obtain ⟨X, hx⟩ := not_forall.mp h
    obtain ⟨hmin,hno⟩ := not_imp.mp hx
    exact ⟨H,X,hn,hmin,hno⟩
  choose H X hH hX hfar using seq
  have ht := tendsto_atTop_mono hH tendsto_natCast_atTop_atTop
  obtain ⟨Y, _, φ, hφ, hlim⟩ := compactConfigs.tendsto_subseq
    (x := X) (fun n => subset_closure (show Configuration (X n) from (hX n).1))
  have hc := capOfLimit hM507 hf hq hm (ht.comp hφ.tendsto_atTop)
    (fun n => hX (φ n)) hlim
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim r hr).exists
  apply hfar (φ n)
  rw [← uniq Y hc]
  refine lt_of_le_of_lt ((shape_dist_le_iff _ _ dist_nonneg).mpr ?_) hn
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
  rw [← dist_eq_norm]
  exact (dist_pi_le_iff dist_nonneg).mp le_rfl i

private lemma smallRelaxation : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    codeQ ≤ codeQ + δ ∧ codeQ + δ < 1 := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds (sub_pos.mpr codeLt))] with δ hδ hsmall
  exact ⟨le_add_of_nonneg_right (le_of_lt hδ), add_lt_of_lt_sub_left hsmall⟩

private lemma softContinuous (s : ℝ) : Continuous (softExp s) :=
  ((continuous_const.mul continuous_id).rexp.sub continuous_const).div_const s

/-- The additive normalization of the first atom is retained in the spectrum. -/
private lemma twoAtoms (s M H : ℝ) (hs : 0 < s) (hH : 0 < H) :
    FiniteSpectrum (cappedPot (softExp s) M 1 H) 2 := by
  refine ⟨by decide, ![1/s, 1/H * Real.exp (-(H*M))], ![s, H], -(1/s), ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨one_div_pos.mpr hs, hs⟩
    · exact ⟨mul_pos (one_div_pos.mpr hH) (Real.exp_pos _), hH⟩
  · intro t _
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      cappedPot, softExp, expPot]
    rw [show H * (t-M) = -(H*M) + H*t by ring, Real.exp_add]
    ring

end M552Work
open M552Work

set_option maxHeartbeats 400000 in
theorem verifiedM552 (hM109 : M109) (hM505 : M505) (hM507 : M507) (hM536 : M536) (hM539 : M539) (hM543 : M543) (hM551 : M551) : M552 := by
  have h1 : eightT1 < 3 := by linarith only [hM536.2.1]
  have h2 : eightT2 < 3 := by linarith only [hM536.2.2.2.1]
  have hs : (0 : ℝ) < 3 := by norm_num
  obtain ⟨δ, ⟨hq,hm⟩, hcap, hpen, r, hr, hrank⟩ :=
    (smallRelaxation.and ((hM539.2 3 hs h1.ne' h2.ne').and
      ((hM543 3 1 hs zero_lt_one h1.ne' h2.ne').and hM551))).exists
  let M := codeQ + δ
  have uniq (Z : Points 8) (hz : capMin (softExp 3) M Z) : shape Z = shape (antiprism M) := by
    simpa only [ite_eq_right h1.not_gt, ite_eq_right h2.not_gt] using (hcap Z hz.1).mp hz
  obtain ⟨H, hH, close, X, hreg, htype⟩ :=
    ((eventually_gt_atTop (3 : ℝ)).and
      ((near hM507 (softContinuous 3) hq hm uniq hr).and hpen)).exists
  simp only [ite_eq_right h1.not_gt, ite_eq_right h2.not_gt] at htype
  have rank := (hrank X hreg.1.1.1) htype (close X hreg.1.1)
  exact hM505 8 2 1 _ X D4d [8] (Or.inr rfl)
    (twoAtoms 3 M H hs (hs.trans hH)) hreg htype rank hM109.2

end Sphere.Proofs
