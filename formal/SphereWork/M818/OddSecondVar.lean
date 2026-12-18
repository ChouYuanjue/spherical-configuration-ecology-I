import SphereWork.M818.OddGeometry
import SphereWork.M818.M1Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open Sphere.Proofs.M818Work.OddGeom

namespace Sphere.Proofs.M818Work.OddGeom

open Sphere.Proofs.M818M1

lemma sum_offdiag_eq_two_mul_sum_lt {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hsym : ∀ i j : Fin n, i < j → F j i = F i j) :
    (∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else F i j))
      = 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j := by
  have hsplit : ∀ i j : Fin n,
      (if i = j then (0 : ℝ) else F i j)
        = (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · have hne : i ≠ j := ne_of_lt h
      have hji : ¬ j < i := not_lt.mpr h.le
      simp [h, hne, hji]
    · simp
    · have hne : i ≠ j := (ne_of_lt h).symm
      have hij : ¬ i < j := not_lt.mpr h.le
      simp [h, hne, hij]
  have hS2 : (∑ i : Fin n, ∑ j : Fin n, (if j < i then F i j else 0))
      = ∑ i : Fin n, ∑ j : Fin n, (if i < j then F i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [h, hsym i j h]
    · simp [h]
  have hS1 : (∑ i : Fin n, ∑ j : Fin n, (if i < j then F i j else 0))
      = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  calc (∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else F i j))
      = ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then F i j else 0) + (if j < i then F i j else 0)) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i : Fin n, ∑ j : Fin n, (if i < j then F i j else 0))
          + (∑ i : Fin n, ∑ j : Fin n, (if j < i then F i j else 0)) := by
        simp [Finset.sum_add_distrib]
    _ = 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j := by
        rw [hS2, hS1]; ring

lemma secondVar_eq_half_sum {n : ℕ} (f : ℝ → ℝ) (X v : Points n) :
    secondVar f X v = (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
      (if i = j then (0 : ℝ) else
        (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
         deriv f ⟪X i, X j⟫ * (2 * ⟪v i, v j⟫ -
           ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))) := by
  let F : Fin n → Fin n → ℝ := fun i j =>
    iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
      deriv f ⟪X i, X j⟫ * (2 * ⟪v i, v j⟫ -
        ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))
  have hsym : ∀ i j : Fin n, i < j → F j i = F i j := by
    intro i j hij
    have h1 : ⟪X j, X i⟫ = ⟪X i, X j⟫ := real_inner_comm _ _
    have h2 : edgeD X v j i = edgeD X v i j := by
      simp only [edgeD]
      rw [real_inner_comm (v j) (X i), real_inner_comm (X j) (v i)]
      ring
    have h3 : ⟪v j, v i⟫ = ⟪v i, v j⟫ := real_inner_comm _ _
    have h4 : ‖v j‖ ^ 2 + ‖v i‖ ^ 2 = ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by ring
    simp only [F, h1, h2, h3, h4]
  have hvar : secondVar f X v =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j := rfl
  rw [hvar, sum_offdiag_eq_two_mul_sum_lt F hsym]
  ring

lemma secondVar_perm {n : ℕ} (f : ℝ → ℝ) (X v : Points n) (σ : Equiv.Perm (Fin n)) :
    secondVar f X v = secondVar f (fun i => X (σ i)) (fun i => v (σ i)) := by
  rw [secondVar_eq_half_sum f X v,
    secondVar_eq_half_sum f (fun i => X (σ i)) (fun i => v (σ i))]
  congr 1
  let G : Fin n → Fin n → ℝ := fun i j =>
    if i = j then (0 : ℝ) else
      (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
       deriv f ⟪X i, X j⟫ * (2 * ⟪v i, v j⟫ -
         ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))
  have hL : (∑ i : Fin n, ∑ j : Fin n,
      (if i = j then (0 : ℝ) else
        (iteratedDeriv 2 f ⟪X (σ i), X (σ j)⟫ *
            (edgeD (fun i => X (σ i)) (fun i => v (σ i)) i j) ^ 2 +
         deriv f ⟪X (σ i), X (σ j)⟫ * (2 * ⟪v (σ i), v (σ j)⟫ -
           ⟪X (σ i), X (σ j)⟫ * (‖v (σ i)‖ ^ 2 + ‖v (σ j)‖ ^ 2)))))
      = ∑ i : Fin n, ∑ j : Fin n, G (σ i) (σ j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [G]
    · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [G, hij, hne, edgeD]
  have hR : (∑ i : Fin n, ∑ j : Fin n, G i j) =
      ∑ i : Fin n, ∑ j : Fin n,
      (if i = j then (0 : ℝ) else
        (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
         deriv f ⟪X i, X j⟫ * (2 * ⟪v i, v j⟫ -
           ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))) := rfl
  have hG : (∑ i : Fin n, ∑ j : Fin n, G (σ i) (σ j)) =
      ∑ i : Fin n, ∑ j : Fin n, G i j := by
    rw [Equiv.sum_comp σ (fun i => ∑ j : Fin n, G i (σ j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp σ (fun j => G i j)
  rw [hL]
  exact hG.symm


lemma cos_eq_cc (j : Fin 8) : Real.cos (ang j) = Sphere.Proofs.M818M1.cc j := by
  rw [cos_ang]
  fin_cases j <;> simp [Sphere.Proofs.M818M1.cc, Sphere.Proofs.M818M1.rr, cosTab]

lemma sin_eq_ss (j : Fin 8) : Real.sin (ang j) = Sphere.Proofs.M818M1.ss j := by
  rw [sin_ang]
  fin_cases j <;> simp [Sphere.Proofs.M818M1.ss, Sphere.Proofs.M818M1.rr, sinTab]

lemma eta_eq_m1eta (j : Fin 8) : eta j = Sphere.Proofs.M818M1.eta j := by
  fin_cases j <;> norm_num [eta, Sphere.Proofs.M818M1.eta]

lemma Xc_eq_M1 (q : ℝ) (j : Fin 8) : Xc q j = Sphere.Proofs.M818M1.Xc q j := by
  simp only [Xc, Sphere.Proofs.M818M1.Xc]
  rw [cos_eq_cc j, sin_eq_ss j, eta_eq_m1eta j]

lemma ec_eq_M1 (j : Fin 8) : ec j = Sphere.Proofs.M818M1.ec j := by
  simp only [ec, Sphere.Proofs.M818M1.ec]
  rw [sin_eq_ss j, cos_eq_cc j]

lemma bc_eq_M1 (q : ℝ) (j : Fin 8) : bc q j = Sphere.Proofs.M818M1.bc q j := by
  simp only [bc, Sphere.Proofs.M818M1.bc]
  rw [cos_eq_cc j, sin_eq_ss j, eta_eq_m1eta j]
  congr 1 <;> ring

lemma origOfCyc_eq_cyc (j : Fin 8) : Sphere.Proofs.M818M1.origOfCyc j = cyc j := by
  fin_cases j <;> rfl

lemma Vvel_eq_mkVel (q : ℝ) (u w : Fin 8 → ℝ) (j : Fin 8) :
    Sphere.Proofs.M818M1.Vvel q u w j = mkVel q u w (cyc j) := by
  rw [mkVel_cyc]
  simp only [Sphere.Proofs.M818M1.Vvel, ec_eq_M1, bc_eq_M1]

lemma Xc_M1_eq_antiprism_comp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (fun i : Fin 8 => antiprism q (Sphere.Proofs.M818M1.origOfCyc i)) =
      Sphere.Proofs.M818M1.Xc q := by
  funext j
  have h := Sphere.Proofs.M818M1.Xc_antiprism q hq0 hq1 (Sphere.Proofs.M818M1.origOfCyc j)
  rwa [Sphere.Proofs.M818M1.cycOfOrig_origOfCyc j] at h

lemma Vvel_comp_eq_mkVel (q : ℝ) (u w : Fin 8 → ℝ) :
    (fun i : Fin 8 => mkVel q u w (Sphere.Proofs.M818M1.origOfCyc i)) =
      Sphere.Proofs.M818M1.Vvel q u w := by
  funext j
  rw [origOfCyc_eq_cyc j]
  exact (Vvel_eq_mkVel q u w j).symm

theorem secondVar_Xc_Vvel_eq_Qlin {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : ℝ → ℝ) (u w : Fin 8 → ℝ) :
    secondVar f (Sphere.Proofs.M818M1.Xc q) (Sphere.Proofs.M818M1.Vvel q u w) =
      Sphere.Proofs.M818M1.Qlin q
        (fun c => deriv f (Sphere.Proofs.M818M1.tval q c))
        (fun c => iteratedDeriv 2 f (Sphere.Proofs.M818M1.tval q c)) u w := by
  rw [secondVar_eq_half_sum]
  simp only [Sphere.Proofs.M818M1.inner_Xc_cls q hq0 hq1]
  rfl

theorem secondVar_antiprism_eq_Qlin {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : ℝ → ℝ) {v : Points 8} (hv : Tangent (antiprism q) v) :
    secondVar f (antiprism q) v =
      Sphere.Proofs.M818M1.Qlin q
        (fun c => deriv f (Sphere.Proofs.M818M1.tval q c))
        (fun c => iteratedDeriv 2 f (Sphere.Proofs.M818M1.tval q c))
        (uCoeff q v) (wCoeff q v) := by
  let σ : Equiv.Perm (Fin 8) :=
    { toFun := Sphere.Proofs.M818M1.origOfCyc
      invFun := Sphere.Proofs.M818M1.cycOfOrig
      left_inv := Sphere.Proofs.M818M1.cycOfOrig_origOfCyc
      right_inv := Sphere.Proofs.M818M1.origOfCyc_cycOfOrig }
  have h1 : secondVar f (antiprism q) v =
      secondVar f (fun i : Fin 8 => antiprism q (Sphere.Proofs.M818M1.origOfCyc i))
        (fun i : Fin 8 => v (Sphere.Proofs.M818M1.origOfCyc i)) :=
    secondVar_perm f (antiprism q) v σ
  rw [h1]
  have hX : (fun i : Fin 8 => antiprism q (Sphere.Proofs.M818M1.origOfCyc i)) =
      Sphere.Proofs.M818M1.Xc q := Xc_M1_eq_antiprism_comp q hq0 hq1
  have hV : (fun i : Fin 8 => v (Sphere.Proofs.M818M1.origOfCyc i)) =
      Sphere.Proofs.M818M1.Vvel q (uCoeff q v) (wCoeff q v) := by
    funext j
    rw [origOfCyc_eq_cyc j, tangent_decomp hq0 hq1 hv j]
    simp only [Sphere.Proofs.M818M1.Vvel, ec_eq_M1, bc_eq_M1]
  rw [hX, hV]
  exact secondVar_Xc_Vvel_eq_Qlin hq0 hq1 f _ _

end Sphere.Proofs.M818Work.OddGeom
