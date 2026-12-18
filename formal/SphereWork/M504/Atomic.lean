import SphereTasks.Part5
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal BigOperators

namespace Sphere.Proofs.M504Work
open Sphere.Tasks

variable {k n : ℕ}

/-! The finite Dirac-measure calculation follows the same in-project method
as the normalized atomic measures in M224. Here the total mass need not be one. -/
def atomMeasure (a w : Fin k → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)

theorem atom_positive {a w : Fin k → ℝ} (hk : 0 < k)
    (h : ∀ i, 0 < w i ∧ 0 < a i) : PosMeasure (atomMeasure a w) := by
  refine ⟨?_,?_,?_⟩
  · have hu : (atomMeasure a w) univ = ENNReal.ofReal (∑ i, w i) := by
      simp only [atomMeasure,sum_apply,smul_apply,smul_eq_mul,
        Measure.dirac_apply_of_mem (mem_univ _),mul_one]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (h i).1.le)]
    let i : Fin k := ⟨0,hk⟩
    have hpos : 0 < ∑ j, w j := lt_of_lt_of_le (h i).1
      (Finset.single_le_sum (fun j _ => (h j).1.le) (Finset.mem_univ i))
    intro h0
    simp only [h0,zero_apply] at hu
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr hpos)) hu.symm
  · rw [atomMeasure,sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : a i ∉ Iic (0:ℝ) := not_le.mpr (h i).2
    simp [smul_apply,hnot]
  · intro t _
    exact integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

def finitePot (a w : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * expPot (a i) t

def atomEnergy (a w : Fin k → ℝ) (Y : Points n) : ℝ :=
  ∑ i, w i * Energy (dot (expPot (a i))) Y

private lemma atom_energy_nn (Y : Points n) (t : ℝ) :
    0 ≤ Energy (dot (expPot t)) Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem atomEnergy_nn {a w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (Y : Points n) :
    0 ≤ atomEnergy a w Y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (atom_energy_nn Y (a i))

theorem atom_value (a w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (Y : Points n) :
    Extended (atomMeasure a w) Y = ENNReal.ofReal (atomEnergy a w Y) := by
  rw [Extended,atomMeasure,lintegral_finsetSum_measure,atomEnergy,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (atom_energy_nn _ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (hw i)]

theorem energy_finitePot (a w : Fin k → ℝ) (Y : Points n) :
    Energy (dot (finitePot a w)) Y = atomEnergy a w Y := by
  unfold atomEnergy Energy dot finitePot
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i : Fin n, ∑ l : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w l * expPot (a l) ⟪Y i,Y j⟫ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem atomEnergy_continuous (a w : Fin k → ℝ) :
    Continuous (atomEnergy (n:=n) a w) := by
  unfold atomEnergy Energy dot expPot
  fun_prop

theorem inner_lt_one {Y : Points n} (hY : Configuration Y) {i j : Fin n}
    (hij : i < j) : ⟪Y i,Y j⟫ < 1 := by
  have hn : 0 < ‖Y i-Y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij.ne (hY.1 h)))
  have hs := sq_pos_of_pos hn
  rw [norm_sub_sq_real,hY.2 i,hY.2 j] at hs
  linarith

def edgeOffset (n : ℕ) (c : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ _ ∈ Finset.univ.filter (fun j : Fin n => i < j), c

theorem energy_of_agreement {f : ℝ → ℝ} {a w : Fin k → ℝ} {c : ℝ} {Y : Points n}
    (hf : ∀ t < 1, f t = c + finitePot a w t) (hY : Configuration Y) :
    Energy (dot f) Y = edgeOffset n c + atomEnergy a w Y := by
  have hEq : Energy (dot f) Y = Energy (dot (fun t => c + finitePot a w t)) Y := by
    unfold Energy dot
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    exact hf _ (inner_lt_one hY (Finset.mem_filter.mp hj).2)
  rw [hEq, ← energy_finitePot]
  simp only [Energy,dot,edgeOffset,Finset.sum_add_distrib]

/-- Original injective minimum is also an absolute minimum of the continuous
finite-spectrum extension on the compact unit-tuples, and all closed minima
have its shape. This derives the absence of colliding rivals from M204,
not from any assumption on the value of the original f at one. -/
theorem closed_minimum {f : ℝ → ℝ} {X : Points n} {a w : Fin k → ℝ} {c : ℝ}
    (h203 : M203) (h204 : M204) (hn : n = 7 ∨ n = 8) (hk : 0 < k)
    (hw : ∀ i, 0 < w i ∧ 0 < a i) (hf : ∀ t < 1, f t = c + finitePot a w t)
    (hMin : UniqueMin f X) :
    (∀ Y : Points n, UnitPoints Y → atomEnergy a w X ≤ atomEnergy a w Y) ∧
    (∀ Y : Points n, UnitPoints Y → atomEnergy a w Y ≤ atomEnergy a w X →
      Configuration Y ∧ shape Y = shape X) := by
  have hμ := atom_positive hk hw
  have hnon : ∀ i, 0 ≤ w i := fun i => (hw i).1.le
  have hnc : 2 ≤ n := by rcases hn with h|h <;> rw [h] <;> norm_num
  obtain ⟨Z,hZ⟩ := (h203 n hnc _ hμ).1
  have cZ := (h204 n hn).1 _ hμ Z hZ
  have hXZ : atomEnergy a w X ≤ atomEnergy a w Z := by
    have he := hMin.1.2 Z cZ
    rw [energy_of_agreement hf hMin.1.1,energy_of_agreement hf cZ] at he
    exact le_of_add_le_add_left he
  have leAll (Y : Points n) (hY : UnitPoints Y) : atomEnergy a w X ≤ atomEnergy a w Y := by
    have hy := hZ.2 Y hY
    rw [atom_value _ _ hnon _,atom_value _ _ hnon _] at hy
    exact hXZ.trans ((ENNReal.ofReal_le_ofReal_iff (atomEnergy_nn hnon _)).mp hy)
  refine ⟨leAll,?_⟩
  intro Y hY hy
  have hyclosed : ClosedMin (atomMeasure a w) Y := by
    refine ⟨hY,fun T hT => ?_⟩
    rw [atom_value _ _ hnon _,atom_value _ _ hnon _]
    exact ENNReal.ofReal_le_ofReal (hy.trans (leAll T hT))
  have cy := (h204 n hn).1 _ hμ Y hyclosed
  refine ⟨cy,hMin.2 Y ⟨cy,?_⟩⟩
  intro T hT
  rw [energy_of_agreement hf cy,energy_of_agreement hf hT]
  exact add_le_add (le_refl _) (hy.trans (leAll T hT.2))

theorem compact_unitPoints (n : ℕ) : IsCompact {X : Points n | UnitPoints X} := by
  simpa only [UnitPoints,mem_sphere_zero_iff_norm] using
    (isCompact_pi_infinite (s := fun _ : Fin n => Metric.sphere (0 : E) 1)
      (fun _ => isCompact_sphere _ _))

end Sphere.Proofs.M504Work
