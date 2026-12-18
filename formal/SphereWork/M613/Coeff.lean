import SphereTasks.Part6
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FunProp

noncomputable section
namespace Sphere.Proofs.M613Work
open scoped BigOperators Topology

/-- An ordinary Taylor coefficient, with the factorial normalization made explicit. -/
def coeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n f 0 / (n.factorial : ℝ)

theorem coeff_zero (f : ℝ → ℝ) : coeff f 0 = f 0 := by simp [coeff]

theorem coeff_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 (0 : ℝ)] g) (n : ℕ) :
    coeff f n = coeff g n := by
  unfold coeff
  rw [h.iteratedDeriv_eq n]

/-- The analytic product rule, restricted to the orders used by the question. -/
theorem coeff_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0)
    (hg : ContDiffAt ℝ 4 g 0) (n : ℕ) (hn : n ≤ 4) :
    coeff (fun x => f x*g x) n =
      ∑ i ∈ Finset.range (n+1), coeff f i * coeff g (n-i) := by
  interval_cases n <;>
    rw [coeff, iteratedDeriv_fun_mul (hf.of_le (by norm_num)) (hg.of_le (by norm_num))] <;>
    norm_num [coeff, Finset.sum_range_succ, Nat.choose, Nat.factorial] <;> ring

/-- For a denominator nonzero at the origin, the quotient jet satisfies the
triangular coefficient recurrence used in the finite edge calculation. -/
theorem coeff_quotient {N D : ℝ → ℝ} (hN : ContDiffAt ℝ 4 N 0)
    (hD : ContDiffAt ℝ 4 D 0) (hd : D 0 ≠ 0) (n : ℕ) (hn : n ≤ 4) :
    (∑ i ∈ Finset.range (n+1), coeff D i * coeff (fun r => N r/D r) (n-i)) =
      coeff N n := by
  have ht : ContDiffAt ℝ 4 (fun r => N r/D r) 0 := hN.div hD hd
  rw [← coeff_mul hD ht n hn]
  refine coeff_congr ?_ n
  have hu : {x : ℝ | x ≠ 0} ∈ 𝓝 (D 0) := by
    exact isOpen_compl_singleton.mem_nhds (by simpa using hd)
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), D r ≠ 0 := hD.continuousAt hu
  filter_upwards [he] with r hr
  field_simp [hr]

theorem coeff_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0)
    (hg : ContDiffAt ℝ 4 g 0) (n : ℕ) (hn : n ≤ 4) :
    coeff (fun x => f x+g x) n = coeff f n + coeff g n := by
  have hf' : ContDiffAt ℝ n f 0 := hf.of_le (by exact_mod_cast hn)
  have hg' : ContDiffAt ℝ n g 0 := hg.of_le (by exact_mod_cast hn)
  simp only [coeff,iteratedDeriv_fun_add hf' hg',add_div]

theorem coeff_const_mul (a : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0)
    (n : ℕ) (hn : n ≤ 4) : coeff (fun r => a * f r) n = a * coeff f n := by
  have hf' : ContDiffAt ℝ n f 0 := hf.of_le (by exact_mod_cast hn)
  simp only [coeff,iteratedDeriv_const_mul a hf',mul_div_assoc]

theorem coeff_pow (m n : ℕ) :
    coeff (fun r : ℝ => r^m) n = if n=m then 1 else 0 := by
  unfold coeff
  rw [iteratedDeriv_pow]
  rcases lt_trichotomy n m with h|rfl|h
  · simp [if_neg h.ne, zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt h))]
  · simp [Nat.descFactorial_self, Nat.factorial_ne_zero]
  · simp [if_neg h.ne', Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem coeff_omitted {f : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0)
    (n : ℕ) (hn : n ≤ 4) : coeff (fun r => r^5 * f r) n = 0 := by
  rw [coeff_mul (by fun_prop) hf n hn]
  apply Finset.sum_eq_zero
  intro i hi
  have hi5 : i ≠ 5 := by have := Finset.mem_range.mp hi; omega
  simp [coeff_pow,hi5]

/-- Agreement up to a smooth multiple of the fifth power. -/
def sameJet (f g : ℝ → ℝ) : Prop :=
  ∃ T : ℝ → ℝ, ContDiffAt ℝ 4 T 0 ∧
    f =ᶠ[𝓝 (0 : ℝ)] fun r => g r + r^5*T r

theorem sameJet_coeff {f g : ℝ → ℝ} (h : sameJet f g) (hg : ContDiffAt ℝ 4 g 0)
    (n : ℕ) (hn : n ≤ 4) : coeff f n = coeff g n := by
  obtain ⟨T,hT,hS⟩ := h
  rw [coeff_congr hS n, coeff_add hg ((by fun_prop : ContDiffAt ℝ 4 (fun r : ℝ => r^5) 0).mul hT) n hn,
    coeff_omitted hT n hn,add_zero]
end Sphere.Proofs.M613Work
