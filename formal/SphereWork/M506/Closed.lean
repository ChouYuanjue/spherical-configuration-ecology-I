/- Positive atomic measure and extended energy, without normalizing total mass.
   Adapted from SphereProofs/M224.lean by @ChouYuanjue (PR #671),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M506.Family
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open MeasureTheory
open scoped ENNReal

variable {n k : ℕ} {X : Points n} {f : ℝ → ℝ}

private def atomic (s a : Fin k → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (a i) • Measure.dirac (s i)

private lemma positive_atomic {s a : Fin k → ℝ} (hk : 0 < k)
    (h : ∀ i, 0 < a i ∧ 0 < s i) : PosMeasure (atomic s a) := by
  refine ⟨?_,?_,?_⟩
  · have hu : 0 < atomic s a Set.univ := by
      simp only [atomic,sum_apply,smul_apply,smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (h i).1.le)]
      exact ENNReal.ofReal_pos.mpr (Finset.sum_pos (fun i _ => (h i).1)
        ⟨⟨0,hk⟩,Finset.mem_univ _⟩)
    intro he
    simp [he] at hu
  · rw [atomic,sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hs : s i ∉ Set.Iic (0:ℝ) := not_le.mpr (h i).2
    simp [smul_apply,hs]
  · intro t _
    exact integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private lemma value {s a : Fin k → ℝ} (h : ∀ i, 0 < a i ∧ 0 < s i) (Y : Points n) :
    Extended (atomic s a) Y = ENNReal.ofReal (∑ i, a i * Energy (dot (expPot (s i))) Y) := by
  have nn (t : ℝ) : 0 ≤ Energy (dot (expPot t)) Y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  rw [Extended,atomic,lintegral_finsetSum_measure,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (h i).1.le (nn _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (h i).1.le]

/-- A limit point of minimizing configurations need only compare well
against distinct configurations. Use a closed minimizer as the specific
competitor, then exclude collisions at the limit itself. -/
theorem limit_config (h203 : M203) (h204 : M204) (hn : n = 7 ∨ n = 8)
    (hf : Model k f) (hu : UnitPoints X)
    (h : ∀ Y : Points n, Configuration Y → Energy (dot f) X ≤ Energy (dot f) Y) :
    Configuration X := by
  obtain ⟨hk,a,s,c,ha,e⟩ := hf
  have hp := positive_atomic hk ha
  obtain ⟨Y,hy⟩ := (h203 n (by omega) _ hp).1
  have he (Z : Points n) :
      Energy (dot f) Z = Energy (dot (fun _ => c)) Z +
        ∑ i, a i * Energy (dot (expPot (s i))) Z := by
    simp only [Energy,dot,e,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hl : Extended (atomic s a) X ≤ Extended (atomic s a) Y := by
    have hle := h Y ((h204 n hn).1 _ hp _ hy)
    rw [he,he] at hle
    rw [value ha,value ha]
    exact ENNReal.ofReal_le_ofReal (le_of_add_le_add_left hle)
  exact (h204 n hn).1 _ hp X ⟨hu,fun Z hz => hl.trans (hy.2 Z hz)⟩

end Sphere.Proofs.M506Work
