import SphereTasks.Part2
import SphereTasks.Part8AB
import SphereTasks.Part8E
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace M807
variable {n : ℕ} {X Y : Points n}

private theorem threshold (hx : Configuration X) {P : Points n} {q r : ℝ}
    (hP : MaxEq P q) (hs : MaxLe X q → shape X = shape P) (hr : r < q) :
    r ≤ maxDot X := by
  have bdd : BddAbove (InnerValues X) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,j,_,rfl⟩
    simpa [hx.2] using le_of_abs_le (abs_real_inner_le_norm (X i) (X j))
  have ub (i j) (lt : i < j) : ⟪X i,X j⟫ ≤ maxDot X :=
    le_csSup bdd ⟨i,j,lt,rfl⟩
  by_contra! small
  have less (i j) (lt : i < j) := (ub i j lt).trans_lt (small.trans hr)
  have eq := hs (fun i j h => (less i j h).le)
  obtain ⟨Q,σ,hQ⟩ := (shape_eq_iff P X).mp eq.symm
  obtain ⟨i,j,hij,hq⟩ := hP.2
  rw [hQ,hQ,Q.inner_map_map] at hq
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h|h
  · exact (less _ _ h).ne hq.symm
  · rw [real_inner_comm] at hq
    exact (less _ _ h).ne hq.symm

private theorem two_atoms (r η H : ℝ) (hη : 0 < η) (hH : 0 < H) :
    ∃ μ, PosMeasure μ ∧ Laplace μ = mixedA r η H := by
  let a := Real.exp (-r/2)
  let b := η*Real.exp (-(2*H*r))
  let atom := fun (w s : ℝ) => ENNReal.ofReal w • Measure.dirac s
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := mul_pos hη (Real.exp_pos _)
  have hint (w s t : ℝ) : Integrable (fun u => expPot u t) (atom w s) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨atom a (1/2) + atom b (2*H),⟨?_,?_,?_⟩,?_⟩
  · intro hz
    have eq := congrArg (fun μ : Measure ℝ => μ Set.univ) hz
    simp [atom,ENNReal.ofReal_eq_zero,not_le.mpr ha] at eq
  · have h : 0 < 2*H := by positivity
    simp [atom,Set.indicator_of_notMem, not_le.mpr h]
  · exact fun t _ => (hint a _ t).add_measure (hint b _ t)
  · funext t
    unfold Laplace
    rw [integral_add_measure (hint _ _ t) (hint _ _ t)]
    simp only [atom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal ha.le,
      ENNReal.toReal_ofReal hb.le,smul_eq_mul]
    unfold mixedA expPot a b
    rw [mul_assoc η,← Real.exp_add,← Real.exp_add]
    ring_nf

private theorem positive_integral {μ : Measure ℝ} {d : ℝ → ℝ}
    (hne : μ ≠ 0) (h : Integrable d μ) (hp : ∀ᵐ s ∂μ, 0 < d s) :
    0 < ∫ s, d s ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hs => hs.le) h).mpr
  by_contra! h0
  have hz : ∀ᵐ s ∂μ, d s = 0 := ae_iff.mpr (le_bot_iff.mp h0)
  have hn := ae_neBot.mpr hne
  obtain ⟨s,hs,hs'⟩ := (hp.and hz).exists
  exact hs.ne' hs'

private theorem unshift (s r t : ℝ) : expPot s r * expPot s (t-r) = expPot s t := by
  unfold expPot
  rw [← Real.exp_add]
  ring_nf

private theorem high (hM829 : M829) (hn : 3 ≤ n) (hx : Configuration X)
    (hy : Configuration Y) {r H : ℝ} (hr : 0 < r) (h1 : r < 1) (hm : r ≤ maxDot X)
    (hY : MaxLt Y r) (he : Energy (dot (fun t => expPot H (t-r))) Y < 1)
    (μ : Measure ℝ) (hμ : PosMeasure μ) (hH : μ (Set.Iio H) = 0) :
    ¬ Minimum (dot (Laplace μ)) X := by
  let p := (Nat.choose n 2 : ℝ)
  let u := (-(n:ℝ)/2-r)/(p-1)
  let R := fun s => Energy (dot (fun t => expPot s (t-r))) Y
  let d := fun s => expPot s r * (1 + (p-1)*expPot s (u-r) - R s)
  have hp : 1 < p := by
    have := Nat.choose_le_choose 2 hn
    have hc : 1 < Nat.choose n 2 := lt_of_lt_of_le (by decide) this
    unfold p
    exact_mod_cast hc
  have hu : u < 1 := by
    have h : (0:ℝ) ≤ n := by positivity
    unfold u
    rw [div_lt_iff₀ (sub_pos.mpr hp)]
    linarith
  have hi : Integrable d μ := by
    have main : Integrable (fun s => expPot s r + (p-1)*expPot s u -
        Energy (dot (expPot s)) Y) μ := by
      apply ((hμ.2.2 r h1).add ((hμ.2.2 u hu).const_mul (p-1))).sub
      unfold Energy dot
      refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => ?_))
      exact hμ.2.2 _ ((hY i j (Finset.mem_filter.mp hj).2).trans h1)
    have eq : d = fun s => expPot s r + (p-1)*expPot s u -
        Energy (dot (expPot s)) Y := by
      funext s
      dsimp [d,R,Energy,dot]
      rw [mul_sub,mul_add,mul_one,mul_left_comm (expPot s r) (p-1),unshift]
      simp only [Finset.mul_sum,unshift]
    rw [eq]
    exact main
  have pos : ∀ᵐ s ∂μ, 0 < d s := by
    have above : ∀ᵐ s ∂μ, H ≤ s := ae_iff.mpr (by simpa [Set.Iio,not_le] using hH)
    filter_upwards [above] with s hs
    have cmp : R s ≤ R H := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_right hs
      exact sub_nonpos.mpr (hY i j (Finset.mem_filter.mp hj).2).le
    have small : R s < 1 := cmp.trans_lt he
    have extra : 0 < (p-1)*expPot s (u-r) := mul_pos (sub_pos.mpr hp) (Real.exp_pos _)
    exact mul_pos (Real.exp_pos _) (by linarith)
  have cmp := (hM829 n X Y r μ hn hx hy hr h1 hm hμ).2
    (positive_integral hμ.1 hi pos)
  exact fun hmin => cmp.not_ge (hmin.2 Y hy)

private theorem mixed (hM829 : M829) (hn : 3 ≤ n) (hx : Configuration X)
    (hy : Configuration Y) {r η H : ℝ} (hr : 0 < r) (h1 : r < 1) (hm : r ≤ maxDot X)
    (hη : 0 < η) (hH : 0 < H) (he : 0 < marginA Y r (mixedA r η H)) :
    ¬ Minimum (dot (mixedA r η H)) X := by
  obtain ⟨μ,hμ,eq⟩ := two_atoms r η H hη hH
  rw [← eq] at he ⊢
  have crit := hM829 n X Y r μ hn hx hy hr h1 hm hμ
  have hc := crit.2 (crit.1.symm ▸ he)
  exact fun hmin => hc.not_ge (hmin.2 Y hy)

end M807

theorem verifiedM807 (hM804 : M804) (hM805 : M805) (hM806 : M806) (hM202 : M202) (hM829 : M829) : M807 := by
  obtain ⟨hy7,hy8,hr7,hr8,e7,e8,m7,m8⟩ := hM806
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have hp := Real.sqrt_nonneg 17
  constructor
  · intro X hx hb
    obtain ⟨P,_,hP,_,_,_,uniq⟩ := hM804
    have hm : 2192/10000 ≤ maxDot X :=
      M807.threshold hx hP (uniq X hx hb) (by unfold tau7; nlinarith)
    refine ⟨M807.high hM829 (by decide) hx hy7 (by norm_num) (by norm_num)
      hm hr7 (lt_trans e7 (by norm_num)),?_⟩
    exact M807.mixed hM829 (by decide) hx hy7 (by norm_num) (by norm_num)
      hm (by norm_num) (by norm_num) (lt_trans (by norm_num) m7)
  · intro X hx hb
    obtain ⟨P,_,hP,_,_,_,uniq⟩ := hM805
    have hm : 280776/1000000 ≤ maxDot X :=
      M807.threshold hx hP (uniq X hx hb) (by unfold jointQ; nlinarith)
    refine ⟨M807.high hM829 (by decide) hx hy8 (by norm_num) (by norm_num)
      hm hr8 (lt_trans e8 (by norm_num)),?_⟩
    exact M807.mixed hM829 (by decide) hx hy8 (by norm_num) (by norm_num)
      hm (by norm_num) (by norm_num) (lt_trans (by norm_num) m8)

end Sphere.Proofs
