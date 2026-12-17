import SphereTasks.Part2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Filter MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace Sphere.Proofs
open Sphere.Tasks

namespace M224Aux

variable {n k : ℕ} {X : Points n} {K : Set (Points n)}

def atomic (a : Fin k → Set.Ioi (0:ℝ)) (p : Fin k → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (a i).val

lemma positive (a : Fin k → Set.Ioi (0:ℝ)) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : PosMeasure (atomic a p) := by
  refine ⟨?_,?_,?_⟩
  · have hu : (atomic a p) Set.univ = 1 := by
      simp only [atomic,sum_apply,smul_apply,smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hs,ENNReal.ofReal_one]
    intro he
    simp [he] at hu
  · rw [atomic,sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ha : (a i).val ∉ Set.Iic (0:ℝ) := not_le.mpr (show (0:ℝ) < (a i).val from (a i).property)
    simp [smul_apply,ha]
  · intro t _
    exact integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma energy_nn (Y : Points n) (s : ℝ) : 0 ≤ Energy (dot (expPot s)) Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

lemma value (a : Fin k → Set.Ioi (0:ℝ)) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i)
    (Y : Points n) :
    Extended (atomic a p) Y =
      ENNReal.ofReal (∑ i, p i * Energy (dot (expPot (a i))) Y) := by
  rw [Extended,atomic,lintegral_finsetSum_measure,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hp i) (energy_nn _ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (hp i)]

lemma finite_test (hM210 : M210) (hn : 2 ≤ n) (hx : Configuration X)
    (hk : CompactRivals K) (hw : ¬StrictWin X K (Set.Ioi 0) (InnerValues X).ncard)
    (k : ℕ) (a : Fin k → Set.Ioi (0:ℝ)) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ Y ∈ K, 0 ≤ ∑ i, p i * gap X Y (a i) := by
  by_contra! h
  obtain ⟨m,w,b,hp',hm,_,hkeep⟩ := hM210 n X _ hn hx (positive a p hp hs)
  refine hw ⟨m,w,b,hp',hm,fun i => (hp'.2.2 i).2,?_⟩
  intro Y hy
  apply (hkeep Y (hk.2.2 Y hy)).2
  rw [value a p hp,value a p hp,ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (energy_nn _ _))]
  simpa only [gap,mul_sub,Finset.sum_sub_distrib,sub_neg] using h Y hy

lemma edge_le {U : ℝ → ℝ} (h : ∀ t, 0 ≤ U t)
    (Y : Points n) (i j : Fin n) (hij : i < j) :
    U ⟪Y i,Y j⟫ ≤ Energy (dot U) Y := by
  let A (l : Fin n) := Finset.univ.filter (fun j => l < j)
  calc
    U ⟪Y i,Y j⟫ ≤ ∑ k ∈ A i, U ⟪Y i,Y k⟫ :=
      Finset.single_le_sum (fun _ _ => h _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
    _ ≤ ∑ l, ∑ k ∈ A l, U ⟪Y l,Y k⟫ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => h _) (Finset.mem_univ i)

lemma target_le (X : Points n) (s : ℝ) (hs : 0 < s) :
    Energy (dot (expPot s)) X ≤ Energy (fun _ _ => 1) X * Real.exp (s * maxDot X) := by
  have hfin : (InnerValues X).Finite := by
    refine (Set.finite_range fun a : Fin n × Fin n => ⟪X a.1,X a.2⟫).subset ?_
    rintro _ ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  unfold Energy
  simp only [Finset.sum_mul,one_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (le_csSup hfin.bddAbove
    ⟨i,j,(Finset.mem_filter.mp hj).2,rfl⟩) hs.le

lemma cap (X : Points n) (s : ℝ) (hs : 0 < s) (Y : Points n)
    (i j : Fin n) (hij : i < j) :
    s * max 0 (⟪Y i,Y j⟫ - maxDot X) + Real.exp (-(s * maxDot X)) * gap X Y s ≤
      Energy (fun _ _ => 1) X := by
  let r := maxDot X
  let e := Real.exp (-(s*r))
  have hn : 0 < e := Real.exp_pos _
  have h1 : s * max 0 (⟪Y i,Y j⟫ - r) ≤ e * Energy (dot (expPot s)) Y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (edge_le (U := expPot s) (fun _ => (Real.exp_pos _).le) Y i j hij) hn.le)
    unfold e expPot
    rw [← Real.exp_add,show -(s*r)+s*⟪Y i,Y j⟫ = s*(⟪Y i,Y j⟫-r) by ring,
      mul_max_of_nonneg _ _ hs.le,mul_zero]
    exact max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (s*(⟪Y i,Y j⟫-r))])
  have h2 := mul_le_mul_of_nonneg_left (target_le X s hs) hn.le
  change e * _ ≤ _ * (_ * Real.exp (s*r)) at h2
  rw [mul_left_comm,show e * Real.exp (s*r) = 1 by
    unfold e; rw [← Real.exp_add,neg_add_cancel,Real.exp_zero],mul_one] at h2
  change s * max 0 (⟪Y i,Y j⟫ - r) + e * gap X Y s ≤ _
  unfold gap
  linarith

lemma cont (X : Points n) (s : ℝ) : Continuous (fun Y => gap X Y s) := by
  unfold gap Energy dot expPot
  fun_prop

local instance pointsBorel (m : ℕ) : MeasurableSpace (Points m) := borel (Points m)

lemma supported {π : Measure (Points n)} [BorelSpace (Points n)]
    (hk : IsCompact K) (hπ : ProbOn K π) (hw : ∀ s : ℝ, 0 < s → 0 ≤ ∫ Y, gap X Y s ∂π) :
    ∀ᵐ Y ∂π, MaxLe Y (maxDot X) := by
  let _ : IsProbabilityMeasure π := ⟨hπ.1⟩
  have hy : ∀ᵐ Y ∂π, Y ∈ K := ae_iff.mpr hπ.2
  have hint (f : Points n → ℝ) (hf : Continuous f) : Integrable f π := by
    have h := hf.continuousOn.integrableOn_compact (μ := π) hk
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hy] at h
  unfold MaxLe
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij => ?_
  let f : Points n → ℝ := fun Y => max 0 (⟪Y i,Y j⟫ - maxDot X)
  have hf : Integrable f π := hint f (by unfold f; fun_prop)
  have hn : 0 ≤ f := fun _ => le_max_left _ _
  let C := Energy (fun _ _ => 1) X
  have hb (s : ℝ) (hs : 0 < s) : s * (∫ Y, f Y ∂π) ≤ C := by
    let e := Real.exp (-(s * maxDot X))
    have hg := hint _ (cont X s)
    have h := integral_mono ((hf.const_mul s).add (hg.const_mul e)) (integrable_const C)
      (fun Y => cap X s hs Y i j hij)
    simp only [Pi.add_apply] at h
    rw [integral_add (hf.const_mul s) (hg.const_mul e),integral_const_mul,
      integral_const_mul,integral_const,probReal_univ,one_smul] at h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (hw s hs))) h
  have he : (∫ Y, f Y ∂π) = 0 := by
    have hi := integral_nonneg (μ := π) hn
    by_contra hne
    have hp := lt_of_le_of_ne hi (Ne.symm hne)
    obtain ⟨s,hs⟩ := exists_gt (max 0 (C / (∫ Y, f Y ∂π)))
    exact (hb s ((le_max_left _ _).trans_lt hs)).not_gt
      ((div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hs))
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hf).mp he] with Y hY
  exact sub_nonpos.mp ((le_max_right (0:ℝ) _).trans (le_of_eq hY))

end M224Aux

open M224Aux in
theorem verifiedM224 (hM210 : M210) (hM217 : M217) : M224 := by
  intro n X K hn hx hk hw
  let _ : MeasurableSpace (Points n) := borel (Points n)
  let _ : BorelSpace (Points n) := ⟨rfl⟩
  obtain ⟨π,hπ,ht⟩ := (hM217 (Points n) K (Set.Ioi (0:ℝ))
    (fun s Y => gap X Y s) 0 hk.1 hk.2.1 (fun s => cont X s)).mpr (finite_test hM210 hn hx hk hw)
  have hlo (s : ℝ) (hs : 0 < s) : 0 ≤ ∫ Y, gap X Y s ∂π := ht ⟨s,hs⟩
  have hy : ∀ᵐ Y ∂π, Y ∈ K := ae_iff.mpr hπ.2
  exact ⟨π,⟨hπ.1,ae_iff.mp (hy.and (supported hk.1 hπ hlo))⟩,hlo⟩

end Sphere.Proofs
