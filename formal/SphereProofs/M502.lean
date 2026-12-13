import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.LinearAlgebra.Vandermonde

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

private def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2)

private def edgeValue {n : ℕ} (X : Points n) (e : Fin n × Fin n) : ℝ := ⟪X e.1,X e.2⟫

private def values {n : ℕ} (X : Points n) : Finset ℝ := (edges n).image (edgeValue X)

private theorem values_mem {n : ℕ} (X : Points n) (t : ℝ) :
    t ∈ values X ↔ t ∈ InnerValues X := by
  simp only [values, Finset.mem_image, edges, Finset.mem_filter, Finset.mem_univ, true_and,
    InnerValues, Set.mem_setOf_eq, edgeValue]
  constructor
  · rintro ⟨⟨i,j⟩,hij,ht⟩
    exact ⟨i,j,hij,ht.symm⟩
  · rintro ⟨i,j,hij,ht⟩
    exact ⟨(i,j),hij,ht.symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem group_fiber {n : ℕ} (X v : Points n) (t : ℝ) :
    (∑ e ∈ (edges n).filter (fun e => edgeValue X e = t), edgeD X v e.1 e.2) = groupedD X v t := by
  classical
  unfold edges groupedD
  simp only [Finset.filter_filter, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [edgeValue]


private theorem grouped_firstVar {n : ℕ} (X v : Points n) (f : ℝ → ℝ) :
    firstVar f X v = ∑ t ∈ values X, deriv f t * groupedD X v t := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to (s := edges n) (t := values X)
    (g := edgeValue X) (fun e he => Finset.mem_image.mpr ⟨e,he,rfl⟩)
    (fun e => deriv f (edgeValue X e) * edgeD X v e.1 e.2)
  have hsum : (∑ t ∈ values X, deriv f t * groupedD X v t) =
      ∑ t ∈ values X, ∑ e ∈ (edges n).filter (fun e => edgeValue X e = t),
        deriv f (edgeValue X e) * edgeD X v e.1 e.2 := by
    apply Finset.sum_congr rfl
    intro t _
    rw [← group_fiber X v t, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    rw [he']
  rw [hsum, hfib]
  simp only [edges, Finset.sum_filter, Fintype.sum_prod_type, edgeValue, firstVar]

private theorem exp_derivative (s t : ℝ) : deriv (expPot s) t = s * Real.exp (s*t) := by
  have h := (Real.hasDerivAt_exp (s*t)).comp t ((hasDerivAt_id t).const_mul s)
  change deriv (fun x => Real.exp (s*x)) t = s * Real.exp (s*t)
  simpa only [Function.comp_def, mul_comm, mul_one] using h.deriv

private theorem values_card {n : ℕ} (X : Points n) : (values X).card = (InnerValues X).ncard := by
  have hset : (↑(values X) : Set ℝ) = InnerValues X := by
    ext t
    exact values_mem X t
  rw [← hset]
  simp

private theorem grouped_outside {n : ℕ} (X v : Points n) (t : ℝ) (ht : t ∉ values X) : groupedD X v t = 0 := by
  rw [← group_fiber]
  apply Finset.sum_eq_zero
  intro e he
  have he' := Finset.mem_filter.mp he
  have : edgeValue X e ∈ values X := Finset.mem_image.mpr ⟨e, he'.1, rfl⟩
  exact False.elim (ht (he'.2 ▸ this))

private theorem exp_integer (j : ℕ) (t : ℝ) :
    Real.exp (((j:ℝ)+1)*t) = Real.exp t * (Real.exp t)^j := by
  rw [show ((j:ℝ)+1)*t = (j:ℝ)*t+t by ring, Real.exp_add, Real.exp_nat_mul]
  ring

private theorem sampled_formula {n : ℕ} (X v : Points n) (j : ℕ) :
    firstVar (expPot ((j:ℝ)+1)) X v = ((j:ℝ)+1) *
      (∑ t ∈ values X, (Real.exp t * groupedD X v t) * (Real.exp t)^j) := by
  rw [grouped_firstVar, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [exp_derivative, exp_integer]
  ring

private theorem reindex_values {n : ℕ} (X : Points n) (f : ℝ → ℝ) :
    (∑ t ∈ values X, f t) = ∑ i : Fin (values X).card, f (((values X).equivFin.symm i).val) := by
  rw [← Finset.sum_coe_sort]
  exact Fintype.sum_equiv (values X).equivFin (fun t => f t.val)
    (fun i => f (((values X).equivFin.symm i).val)) (fun t => by simp)

set_option maxHeartbeats 2000000 in
theorem verifiedM502 (hM125 : M125) : M502 := by
  intro n m X v hX hcard
  let N := (values X).card
  have hNm : N ≤ m := by dsimp [N]; rw [values_card]; exact hcard
  let node : Fin N → ℝ := fun i => (((values X).equivFin.symm i).val)
  have hnode : Function.Injective node := by
    intro i j hij
    apply (values X).equivFin.symm.injective
    apply Subtype.ext
    exact hij
  constructor
  · intro hfirst
    have hzero : (fun i : Fin N => Real.exp (node i) * groupedD X v (node i)) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (Real.exp_injective.comp hnode)
      intro i
      let j : Fin m := Fin.castLE hNm i
      have hf := hfirst j
      have hrow := sampled_formula X v i.val
      rw [reindex_values] at hrow
      have hj : (j.val:ℝ)+1 ≠ 0 := by positivity
      have hh : firstVar (expPot ((i.val:ℝ)+1)) X v = 0 := by simpa [j] using hf
      rw [hh] at hrow
      have hz := (mul_eq_zero.mp hrow.symm).resolve_left hj
      simpa only [node, Function.comp_apply] using hz
    funext t
    by_cases ht : t ∈ values X
    · let j : Fin N := (values X).equivFin ⟨t,ht⟩
      have hj : node j = t := by simp [node,j]
      have hzi := congrFun hzero j
      simp only [Pi.zero_apply, hj] at hzi
      exact (mul_eq_zero.mp hzi).resolve_left (ne_of_gt (Real.exp_pos t))
    · exact grouped_outside X v t ht
  · intro hgroup j
    rw [grouped_firstVar]
    simp [hgroup]
end
end Sphere.Proofs
