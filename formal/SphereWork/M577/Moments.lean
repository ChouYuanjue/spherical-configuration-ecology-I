import SphereWork.M577.Gram

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {u v : Vec 3} {q : ℝ}

/-- Twelve contacts, four opposite pairs, and two occurrences of each
one-class inner product. -/
lemma Pair.energy (h : Pair u v q) (f : ℝ → ℝ) :
    Energy (dot f) (signed u v) =
      12*f q + 4*f (-3*q) +
        2 * ∑ i, (f (2 * u i - 1) + f (2 * v i - 1)) := by
  simp only [Energy,dot,h.inner,Finset.sum_filter]
  norm_num [Fin.sum_univ_eight,Fin.sum_univ_three,gram,side,label,common,select]
  ring

def deviations (u v : Vec 3) (i : Fin 3) := u i + v i - 2/3
def squares (A : Vec 3) : ℝ := ∑ i, A i ^ 2
def triple (A : Vec 3) : ℝ := ∏ i, A i

lemma Pair.sum_zero (h : Pair u v q) : ∑ i, deviations u v i = 0 := by
  simp only [deviations,Finset.sum_sub_distrib,Finset.sum_add_distrib,h.su,h.sv]
  norm_num

private lemma cubes (A : Vec 3) (hz : ∑ i, A i = 0) :
    ∑ i, A i ^ 3 = 3 * triple A := by
  rw [Fin.sum_univ_three] at hz
  have h : A 2 = -A 0 - A 1 := by linarith
  rw [Fin.sum_univ_three,triple,Fin.prod_univ_three,h]
  ring

lemma Pair.second (h : Pair u v q) :
    moment (signed u v) 2 = 20/3 + 8 * squares (deviations u v) := by
  have each (i) : (2 * u i - 1)^2 + (2 * v i - 1)^2 =
      4 * deviations u v i ^ 2 + 4/3 * deviations u v i + (10/9 - 8*q^2) := by
    unfold deviations
    linarith only [h.uv i]
  rw [moment,h.energy]
  simp only [each,Finset.sum_add_distrib,← Finset.mul_sum,h.sum_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,squares]
  ring

def thirdConst (q : ℝ) := -52/9 + 48*q^2 - 96*q^3

lemma Pair.third (h : Pair u v q) :
    moment (signed u v) 3 =
      thirdConst q + 8 * squares (deviations u v) + 48 * triple (deviations u v) := by
  have each (i) : (2 * u i - 1)^3 + (2 * v i - 1)^3 =
      8 * deviations u v i ^ 3 + 4 * deviations u v i ^ 2 +
      (2/3 - 24*q^2) * deviations u v i + (-26/27 + 8*q^2) := by
    unfold deviations
    linear_combination (24 - 24 * (u i + v i)) * h.uv i
  rw [moment,h.energy]
  simp only [each,Finset.sum_add_distrib,← Finset.mul_sum,h.sum_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,squares,
    cubes _ h.sum_zero,thirdConst]
  ring

end Sphere.Proofs.M577Work
