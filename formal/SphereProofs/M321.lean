import SphereTasks.Part3
import Mathlib.Tactic.Linarith

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M321Aux

lemma weight (f : Fin 7 → ℝ) (s : Set (Fin 7)) (w : ℝ)
    (hn : ∀ i, 0 ≤ f i) (hw : ∀ i ∈ s, w ≤ f i) :
    (s.ncard : ℝ) * w ≤ ∑ i, f i := by
  classical
  let hs := s.toFinite
  calc
    _ = ∑ _i ∈ hs.toFinset, w := by rw [Set.ncard_eq_toFinset_card s hs, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ hs.toFinset, f i := Finset.sum_le_sum fun i hi => hw i (by simpa using hi)
    _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => hn i)

end M321Aux

open M321Aux in
theorem verifiedM321 (hM302 : M302) (hM303 : M303) (hM320 : M320) : M321 := by
  intro X hX hmax
  have hu := (hM303 X hX).1.2
  -- Relax the cap to a rational value before applying the row identities.
  let q : ℝ := 271/1000
  have hq : MaxLe X q := by
    intro i j hij
    have hv : qRef < 0.270701822747184 := hM320.2.2.2.2.2.1
    exact (hmax i j hij).trans (hv.le.trans (by norm_num [q]))
  let D := gapEntry X q
  obtain ⟨hs,hp⟩ := (hM302 7 (by decide) X q hu hq).mp hX.2
  have ds i j : D i j = D j i := by simp [D,gapEntry,dGram,eq_comm,real_inner_comm]
  have dz i : D i i = 0 := by simp [D,gapEntry]
  have dn i j : 0 ≤ D i j := by
    rcases lt_trichotomy i j with h|h|h
    · simpa [D,gapEntry,dGram,h.ne] using sub_nonneg.mpr (hq i j h)
    · rw [h,dz]
    · rw [ds]; simpa [D,gapEntry,dGram,h.ne] using sub_nonneg.mpr (hq j i h)
  have edge i j : negativeEdge X i j ↔ 878/1000 ≤ D i j := by
    by_cases h : i = j
    · subst j
      rw [dz]
      norm_num [negativeEdge,dGram,real_inner_self_eq_norm_sq,hu]
    · simp only [negativeEdge,D,gapEntry,ite_eq_right h,q]
      constructor <;> intro he <;> linarith
  -- Separate both diagonal corrections; the surviving linear term is negative.
  have gram i j : (∑ k, D i k * D j k) =
      q*(7*q+7/3) + (2-2*q-7/3)*D i j -
      (if i = j then (1-q)*(1-q-7/3) else 0) := by
    have ht := hp i j
    simp only [Nat.cast_ofNat] at ht
    change (∑ k, (D i k - if i = k then 1-q else 0) *
      (D k j - if k = j then 1-q-7/3 else 0)) = _ at ht
    simp only [sub_mul,mul_sub,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
    simp_rw [ds j]
    split_ifs at * <;> linarith
  have cross i j (h : i ≠ j) : (∑ k, D i k * D j k) =
      q*(7*q+7/3) + (2-2*q-7/3)*D i j := by rw [gram,ite_eq_right h,sub_zero]
  refine ⟨?_,?_,?_⟩
  · intro i
    have hr : ∑ j, D i j = 1+6*q := by
      have t := hs i
      norm_num [D,q] at t ⊢
      exact t
    constructor
    · apply (Set.ncard_pos).mpr
      by_contra he
      have hb : ∀ j, D i j ≤ 878/1000 := by
        intro j
        exact le_of_not_ge fun h => he ⟨j,(edge i j).mpr h⟩
      have hl := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => mul_le_mul_of_nonneg_right (hb j) (dn i j))
      rw [gram,ite_eq_left rfl,dz,← Finset.mul_sum,hr] at hl
      norm_num [q] at hl
    · have hw := weight (D i) {j | negativeEdge X i j} (878/1000) (dn i)
        (fun j hj => (edge i j).mp hj)
      rw [hr] at hw
      by_contra! h
      have hc : (3:ℝ) ≤ ({j | negativeEdge X i j}.ncard : ℝ) := by exact_mod_cast h
      unfold q at hw
      linarith
  · intro i j k e f g
    have hij := (edge i j).mp e
    have hjk := (edge j k).mp f
    have hik := (edge k i).mp g
    rw [ds k] at hik
    have ne : i ≠ j := by intro h; rw [h,dz] at hij; norm_num at hij
    have hl := Finset.single_le_sum (s := Finset.univ) (f := fun l => D i l * D j l)
      (fun l _ => mul_nonneg (dn i l) (dn j l)) (Finset.mem_univ k)
    rw [cross i j ne] at hl
    have hm := mul_le_mul hik hjk (by norm_num) (dn i k)
    unfold q at hl
    linarith
  · intro i j ne
    let s := {k | negativeEdge X i k ∧ negativeEdge X j k}
    have hw := weight (fun k => D i k * D j k) s ((878/1000)^2)
      (fun k => mul_nonneg (dn i k) (dn j k)) (by
        intro k hk
        rw [sq]
        exact mul_le_mul ((edge i k).mp hk.1) ((edge j k).mp hk.2) (by norm_num) (dn i k))
    rw [cross i j ne] at hw
    change s.ncard ≤ 1
    by_contra! h
    have hc : (2:ℝ) ≤ (s.ncard : ℝ) := by exact_mod_cast h
    unfold q at hw
    linarith [dn i j]

end Sphere.Proofs
