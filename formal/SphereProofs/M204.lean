import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace BigOperators

namespace M204Proof

variable {μ : Measure ℝ} {n : ℕ}

private lemma reference (n : ℕ) : ∃ Y : Points n, Configuration Y := by
  let x := fun i : Fin n => xyz i.val 1 0
  have hn (i : Fin n) : ‖x i‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro eq
    have h := congrArg (fun u : E => u 1) eq
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  refine ⟨fun i => ‖x i‖⁻¹ • x i, ?_, ?_⟩
  · intro i j e
    have h := congrArg (fun u : E => u 1) e
    have k := congrArg (fun u : E => u 0) e
    change ‖x i‖⁻¹ * (1 : ℝ) = ‖x j‖⁻¹ * 1 at h
    change ‖x i‖⁻¹ * (i.val : ℝ) = ‖x j‖⁻¹ * j.val at k
    rw [mul_one, mul_one] at h
    rw [← h] at k
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ (inv_ne_zero (hn i)) k))
  · intro i
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (hn i)]

private lemma endpoint (hp : PosMeasure μ)
    (hi : Integrable (fun s => expPot s 1) μ) (hm : M401) (hr : M201) :
    positiveShift (Laplace μ) (Set.Icc (-1) 1) := by
  have hs : Spectrum (Laplace μ) :=
    (hr _).mpr ⟨μ, 0, hp, fun t _ => (zero_add _).symm⟩
  obtain ⟨c, hc, hsum⟩ := hm _ hs
  refine ⟨c, hc, fun t ht => ?_⟩
  rcases ht.2.eq_or_lt with rfl | hlt
  · have hc0 : 0 ≤ c 0 := by
      have h : HasSum (fun j => c j * (1+(-1:ℝ))^j) (c 0) := by
        simpa using hasSum_single (f := fun j => c j * (1+(-1:ℝ))^j) 0
          (fun j hj => by simp [zero_pow hj])
      rw [h.unique (hsum (-1) ⟨le_rfl, by norm_num⟩).1]
      exact integral_nonneg (fun _ => (Real.exp_pos _).le)
    have hc' (j : ℕ) : 0 ≤ c j := by
      rcases j with _ | j
      · exact hc0
      · exact (hc _ (Nat.succ_pos j)).le
    have hspos : ∀ᵐ s ∂μ, 0 < s := by
      rw [ae_iff]
      simpa only [not_lt, Set.Iic] using hp.2.1
    have lim : Tendsto (Laplace μ) (𝓝[<] (1 : ℝ)) (𝓝 (Laplace μ 1)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun s => expPot s 1)
        (F := fun t s => expPot s t) (f := fun s => expPot s 1)
      · exact Eventually.of_forall fun t =>
          (show Continuous (fun s => expPot s t) by unfold expPot; fun_prop).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with t ht
        filter_upwards [hspos] with s hs'
        unfold expPot
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt ht) hs'.le)
      · exact hi
      · exact Eventually.of_forall fun s =>
          (show Continuous (expPot s) by unfold expPot; fun_prop).continuousWithinAt
    have near : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ico (-1 : ℝ) 1 :=
      Ico_mem_nhdsLT (by norm_num)
    let a (t : ℝ) (j : ℕ) := c j * (1+t)^j
    have bound (S : Finset ℕ) : ∑ j ∈ S, a 1 j ≤ Laplace μ 1 := by
      have cont : Continuous (fun t => ∑ j ∈ S, a t j) := by unfold a; fun_prop
      refine le_of_tendsto_of_tendsto cont.continuousWithinAt lim ?_
      filter_upwards [near] with t ht'
      have H := (hsum t ht').1
      rw [← H.tsum_eq]
      exact H.summable.sum_le_tsum _ fun j _ =>
        mul_nonneg (hc' j) (pow_nonneg (by linarith [ht'.1]) _)
    have hs1 : Summable (a 1) :=
      summable_of_sum_le (fun j => mul_nonneg (hc' j) (by positivity)) bound
    suffices (∑' j, a 1 j) = Laplace μ 1 by exact this ▸ hs1.hasSum
    apply le_antisymm
    · exact le_of_tendsto hs1.hasSum (Eventually.of_forall bound)
    · refine le_of_tendsto lim ?_
      filter_upwards [near] with t ht'
      have H := (hsum t ht').1
      rw [← H.tsum_eq]
      exact H.summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [ht'.1]) (by linarith [ht'.2]) j) (hc' j)) hs1
  · exact (hsum _ ⟨ht.1, hlt⟩).1

private lemma interchange (hp : PosMeasure μ)
    (hi : Integrable (fun s => expPot s 1) μ) (X : Points n) (hx : UnitPoints X) :
    Extended μ X = ENNReal.ofReal (Energy (dot (Laplace μ)) X) := by
  have edge (i j : Fin n) : Integrable (fun s => expPot s ⟪X i, X j⟫) μ := by
    have hu : ⟪X i, X j⟫ ≤ 1 := by
      simpa [hx i, hx j] using (abs_le.mp (abs_real_inner_le_norm (X i) (X j))).2
    rcases hu.eq_or_lt with e | lt
    · rw [e]
      exact hi
    · exact hp.2.2 _ lt
  have row (i : Fin n) : Integrable (fun s => ∑ j ∈ Finset.univ.filter (fun j => i < j),
      expPot s ⟪X i, X j⟫) μ := integrable_finsetSum _ fun j _ => edge i j
  have hI : Integrable (fun s => Energy (dot (expPot s)) X) μ :=
    integrable_finsetSum _ fun i _ => row i
  have hnn : 0 ≤ᵐ[μ] fun s => Energy (dot (expPot s)) X :=
    Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  unfold Extended
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn]
  congr 1
  unfold Energy dot Laplace
  rw [integral_finsetSum _ (fun i _ => row i)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => edge i j

set_option maxHeartbeats 500000 in
private lemma distinct (hp : PosMeasure μ) (hn : 2 ≤ n) (X : Points n)
    (hx : ClosedMin μ X) (hr : M201) (he : M203) (ht : M410) (hs : M401)
    (h78 : n = 7 ∨ n = 8) : Configuration X := by
  by_cases inj : Function.Injective X
  · exact ⟨inj, hx.1⟩
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨i, j, heq, hne⟩ := inj
  have coll : ∃ i j, i < j ∧ X i = X j := by
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact ⟨i, j, lt, heq⟩
    · exact ⟨j, i, gt, heq.symm⟩
  obtain ⟨a, b, hab, eq⟩ := coll
  obtain ⟨Y, hy⟩ := reference n
  have hi : Integrable (fun s => expPot s 1) μ := by
    refine ⟨(show Continuous (fun s => expPot s 1) by unfold expPot; fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (f := fun s => expPot s 1) (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr ?_⟩
    have fin : Extended μ Y < ⊤ := by
      rw [((he n hn μ hp).2 Y hy).1]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (hx.2 Y hy.2) fin)
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    have hi' : ⟪X a, X b⟫ = 1 := by rw [eq, real_inner_self_eq_norm_sq, hx.1 b, one_pow]
    calc
      _ = expPot s ⟪X a, X b⟫ := by rw [hi']
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => a < j), expPot s ⟪X a, X j⟫ :=
        Finset.single_le_sum (f := fun j => expPot s ⟪X a, X j⟫) (fun _ _ => (Real.exp_pos _).le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
      _ ≤ Energy (dot (expPot s)) X :=
        Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.univ.filter (fun j => i < j),
          expPot s ⟪X i, X j⟫) (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (Finset.mem_univ a)
  refine ((ht n h78 X).2 _ (endpoint hp hi hs hr) hx.1 ?_).2
  intro Z hz
  have cmp := hx.2 Z hz
  rw [interchange hp hi X hx.1, interchange hp hi Z hz] at cmp
  refine (ENNReal.ofReal_le_ofReal_iff ?_).mp cmp
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg (fun _ => (Real.exp_pos _).le)

end M204Proof

theorem verifiedM204 (hM201 : M201) (hM203 : M203) (hM410 : M410) (hM401 : M401) : M204 := by
  intro n h78
  have hn : 2 ≤ n := by omega
  have dist : ∀ μ, PosMeasure μ → ∀ X : Points n, ClosedMin μ X → Configuration X :=
    fun _ hp X hx => M204Proof.distinct hp hn X hx hM201 hM203 hM410 hM401 h78
  have existsDot : ∀ f, Spectrum f → ∃ X : Points n, Minimum (dot f) X := by
    intro f hf
    obtain ⟨μ, c, hp, e⟩ := (hM201 f).mp hf
    obtain ⟨X, hx⟩ := (hM203 n hn μ hp).1
    have hc := dist μ hp X hx
    have hm := ((hM203 n hn μ hp).2 X hc).2.mp hx
    let C := ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c
    have shift (Y : Points n) (hy : Configuration Y) :
        Energy (dot f) Y = C + Energy (dot (Laplace μ)) Y := by
      unfold Energy C dot
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => e _ ?_
      have neq := hy.1.ne (Finset.mem_filter.mp hj).2.ne
      have hpos := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr neq))
      rw [norm_sub_sq_real, hy.2 i, hy.2 j] at hpos
      linarith
    refine ⟨X, hc, fun Y hy => ?_⟩
    rw [shift _ hc, shift _ hy]
    exact add_le_add_right (hm.2 Y hy) _
  refine ⟨dist, ?_, existsDot⟩
  intro V hv
  let f := fun t : ℝ => V (2-2*t)
  obtain ⟨X, hx, hm⟩ := existsDot f ⟨V, hv, 0, fun _ _ => (add_zero _).symm⟩
  have he (Y : Points n) (hy : Configuration Y) : Energy (chord V) Y = Energy (dot f) Y := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold chord dot f
    rw [norm_sub_sq_real, hy.2 i, hy.2 j]
    congr 1
    ring
  refine ⟨X, hx, fun Y hy => ?_⟩
  rw [he _ hx, he _ hy]
  exact hm Y hy

end Sphere.Proofs
