import SphereWork.M560.Limits
import SphereWork.M560.Interior

noncomputable section
open Filter Set
open scoped Topology BigOperators RealInnerProductSpace
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

lemma mixed_admissible {s p η : ℝ} (hs : 0<s) (hp : 0<p) (he : 0<η) :
    Admissible (fun d : ℝ => (d/2)^(-p)+p*η*Real.exp (s*(1-d/2))) := by
  let U := fun d : ℝ => (d/2)^(-p)
  let V := fun d : ℝ => p*η*Real.exp (s*(1-d/2))
  have hU : Admissible U := rieszAdmissible hp
  have hV : Admissible V := by
    have h := admissible_mixture (k:=1) (by decide) (fun _ => p*η) (fun _ => s)
      (fun _ => ⟨mul_pos hp he,hs⟩)
    simpa [V] using h
  obtain ⟨_,D,hD,dD⟩ := (admissible_iff_sequence _).mp hU
  obtain ⟨_,F,hF,dF⟩ := (admissible_iff_sequence _).mp hV
  apply (admissible_iff_sequence _).mpr
  constructor
  · refine ⟨2,4,by norm_num,by norm_num, ne_of_gt ?_⟩
    apply add_lt_add
    · norm_num only [show (2:ℝ)/2=1 by norm_num,show (4:ℝ)/2=2 by norm_num,Real.one_rpow]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    · apply mul_lt_mul_of_pos_left _ (mul_pos hp he)
      apply Real.exp_lt_exp.mpr
      exact mul_lt_mul_of_pos_left (by norm_num) hs
  · refine ⟨fun k d => D k d + F k d,by change (fun d => D 0 d + F 0 d) = _; rw [hD,hF],?_⟩
    intro k d hd
    exact ⟨(dD k d hd).1.add (dF k d hd).1, by
      rw [mul_add];exact add_nonneg (dD k d hd).2 (dF k d hd).2⟩

lemma mixed_min_realizable {s p η : ℝ} (hs : 0<s) (hp : 0<p) (hη : 0<η)
    {n : ℕ} {X : Points n} (hmin : Minimum (dot (mixed s p η)) X) : Realizable X := by
  let V := fun d : ℝ => (d/2)^(-p)+p*η*Real.exp (s*(1-d/2))
  have heq (Z : Points n) (hz : Configuration Z) :
      Energy (chord V) Z = p * Energy (dot (mixed s p η)) Z + Energy (dot (fun _ => 1)) Z := by
    unfold Energy dot chord
    simp only [Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [mixed,rieszNormal,if_neg (ne_of_gt hp),expPot,V]
    rw [norm_sub_sq_real,hz.2 i,hz.2 j]
    rw [show ((1:ℝ)^2-2*⟪Z i,Z j⟫+1^2)/2 = 1-⟪Z i,Z j⟫ by ring]
    rw [show 1-(1-⟪Z i,Z j⟫)=⟪Z i,Z j⟫ by ring]
    field_simp [hp.ne'];ring
  refine ⟨V,mixed_admissible hs hp hη,hmin.1,fun Y hy => ?_⟩
  rw [heq X hmin.1,heq Y hy]
  exact add_le_add (mul_le_mul_of_nonneg_left (hmin.2 Y hy) hp.le) (le_of_eq rfl)

end Sphere.Work.M560
