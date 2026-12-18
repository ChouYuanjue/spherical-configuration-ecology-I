import SphereWork.M582.Pairs

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X y z : Points n} {q : ℝ}

private lemma gap_exp (a b : ℝ) :
    0 ≤ Real.exp b - Real.exp a - Real.exp a * (b-a) ∧
    (Real.exp b - Real.exp a - Real.exp a * (b-a) = 0 → a = b) := by
  have e : Real.exp (b-a) * Real.exp a = Real.exp b := by
    rw [← Real.exp_add,sub_add_cancel]
  have p := Real.exp_pos a
  constructor
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) p.le
    rw [e] at h
    linarith
  intro h
  by_contra ne
  have h' := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (sub_ne_zero.mpr (Ne.symm ne))) p
  rw [e] at h'
  linarith

/-- Equality in the sum of exponential tangent bounds gives equality edge by edge. -/
lemma equal_weights (ty : Tangent X y) (tz : Tangent X z) (e : pairs (weight X q y) = pairs (weight X q z))
    (d : work X q y y = work X q y z) : weight X q y = weight X q z := by
  let G i j := weight X q z i j - weight X q y i j -
    weight X q y i j * (edgeD X z i j - edgeD X y i j)
  have g (i j) : 0 ≤ G i j ∧ (G i j = 0 → weight X q y i j = weight X q z i j) := by
    by_cases h : ⟪X i,X j⟫ = q
    · simp only [G,weight,ite_eq_left h]
      have b := gap_exp (edgeD X y i j) (edgeD X z i j)
      exact ⟨b.1,fun z => congrArg Real.exp (b.2 z)⟩
    · simp [G,weight,h]
  have total : pairs G = 0 := by
    rw [work_pairs,work_pairs] at d
    simp only [G,pairs,mul_sub,Finset.sum_sub_distrib] at e d ⊢
    rw [d,e]; ring
  have eq (i j) (h : i < j) : weight X q y i j = weight X q z i j := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => (g i j).1))).mp total i (Finset.mem_univ i)
    exact (g i j).2 ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (g i j).1)).mp hrow j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩))
  funext i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact eq i j h
  · simp only [weight,edgeD,real_inner_comm (X i) (y i),real_inner_comm (X i) (z i),ty i,tz i]
  · rw [weight_sym X q y i j,weight_sym X q z i j,eq j i h]

lemma wperm {u v : Points n} {σ : Equiv.Perm (Fin n)}
    (e : ∀ i j, edgeD X v i j = edgeD X u (σ i) (σ j))
    (ez : ∀ i j, weight X q y i j = weight X q y (σ i) (σ j)) :
    work X q y v = work X q y u := by
  let a i j := weight X q y i j * edgeD X u i j
  have h (i j) : a i j = a j i := by
    unfold a; rw [de_sym X u i j,weight_sym X q y i j]
  rw [work_pairs,work_pairs]
  change _ = pairs a
  rw [← pair_perm a h σ]
  apply congrArg pairs
  funext i j
  rw [ez i j,e]

end Sphere.Proofs.M582Work
