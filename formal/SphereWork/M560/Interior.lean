import SphereTasks.Part5
import SphereFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Filter Set
open scoped Topology BigOperators RealInnerProductSpace
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

private def rieszCoeff (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => rieszCoeff p k * (p+k)/2

private lemma coef_pos {p : ℝ} (hp : 0 < p) (k : ℕ) : 0 < rieszCoeff p k := by
  induction k with
  | zero => simp [rieszCoeff]
  | succ k ih => simp only [rieszCoeff]; positivity

private def rieszD (p : ℝ) (k : ℕ) (x : ℝ) :=
    (-1:ℝ)^k * rieszCoeff p k * (x/2)^(-p-k)

lemma rieszAdmissible {p : ℝ} (hp : 0 < p) : Admissible (fun d : ℝ => (d/2)^(-p)) := by
  apply (admissible_iff_sequence _).mpr
  constructor
  · refine ⟨2,4,by norm_num,by norm_num,?_⟩
    norm_num only [Nat.ofNat_pos,one_div,show (2:ℝ)/2 = 1 by norm_num,
      show (4:ℝ)/2 = 2 by norm_num,Real.one_rpow]
    exact ne_of_gt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  · refine ⟨rieszD p, ?_, ?_⟩
    · funext d; simp [rieszD,rieszCoeff]
    · intro k d hd
      have hd2 : 0 < d/2 := by positivity
      have hder : HasDerivAt (fun x : ℝ => x/2) (1/2) d := (hasDerivAt_id d).div_const 2
      have hpow := hder.rpow_const (p:=-p-k) (Or.inl (ne_of_gt hd2))
      constructor
      · have hh := hpow.const_mul ((-1:ℝ)^k * rieszCoeff p k)
        change HasDerivAt (fun x : ℝ => (-1:ℝ)^k * rieszCoeff p k * (x/2)^(-p-k))
          (rieszD p (k+1) d) d
        convert hh using 1 <;> first | rfl | (simp only [rieszD,rieszCoeff,pow_succ,Nat.cast_succ]; rw [show -p - ((k:ℝ)+1) = (-p-k)-1 by ring]; ring)
      · unfold rieszD
        have hc := (coef_pos hp k).le
        have hpowpos := (Real.rpow_pos_of_pos hd2 (-p-(k:ℝ))).le
        nlinarith [mul_nonneg (sq_nonneg ((-1:ℝ)^k)) (mul_nonneg hc hpowpos)]

lemma normalized_is_realizable {p : ℝ} (hp : 0 < p) {n : ℕ} {X : Points n}
    (hmin : Minimum (dot (rieszNormal p)) X) : Realizable X := by
  let V : ℝ → ℝ := fun d => (d/2)^(-p)
  have heq (Z : Points n) (hz : Configuration Z) :
      Energy (chord V) Z = p * Energy (dot (rieszNormal p)) Z + Energy (dot (fun _ => 1)) Z := by
    unfold Energy dot chord
    simp only [Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [rieszNormal,if_neg (ne_of_gt hp)]
    unfold V
    rw [norm_sub_sq_real,hz.2 i,hz.2 j]
    rw [show ((1:ℝ)^2-2*⟪Z i,Z j⟫+1^2)/2 = 1-⟪Z i,Z j⟫ by ring]
    field_simp [hp.ne']
    <;> ring
  refine ⟨V,rieszAdmissible hp,hmin.1,fun Y hy => ?_⟩
  rw [heq X hmin.1,heq Y hy]
  have h := mul_le_mul_of_nonneg_left (hmin.2 Y hy) hp.le
  exact add_le_add h (le_of_eq rfl)

lemma below_log (h558 : M558) {u : ℝ} (hu : u ∈ Set.Ioo codeQ logHeight) :
    Realizable (antiprism u) := by
  obtain ⟨h,hz,hc,hl,hm⟩ := h558
  have hev : ∀ᶠ p in atTop, h p < u := hl (Iio_mem_nhds hu.1)
  obtain ⟨R,hR⟩ := (hev.and (eventually_ge_atTop (0:ℝ))).exists
  have inc : Set.Icc 0 R ⊆ Set.Ici 0 := fun _ hx => hx.1
  have hu' : u ∈ Set.Ioo (h R) (h 0) := ⟨hR.1,hz.symm ▸ hu.2⟩
  obtain ⟨p,hp,he⟩ := intermediate_value_Ioo' hR.2 (hc.mono inc) hu'
  rw [←he]
  exact normalized_is_realizable hp.1 (hm p hp.1.le).2.1

end Sphere.Work.M560
