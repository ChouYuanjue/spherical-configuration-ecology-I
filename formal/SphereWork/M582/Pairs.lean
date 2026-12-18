/- Symmetric pair sums, adapting the doubling argument of
   SphereWork/M584/Move.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
import SphereWork.M582.Shape

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X : Points n} {q : ℝ}

def pairs (a : Fin n → Fin n → ℝ) :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), a i j

lemma twice (a : Fin n → Fin n → ℝ) (sym : ∀ i j, a i j = a j i) :
    pairs a + pairs a = ∑ i, ∑ j, if i = j then 0 else a i j := by
  let e (i j : Fin n) := if i < j then a i j else 0
  have h : pairs a = ∑ i, ∑ j, e i j := by
    simp only [pairs,e,Finset.sum_filter]
  have he (i j : Fin n) : (if i = j then 0 else a i j) = e i j + e j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [e,h,h.ne,h.not_gt]
    · simp [h,e]
    · simp [e,h,h.ne',h.not_gt,sym i j]
  simp only [h,he,Finset.sum_add_distrib]
  exact congrArg ((∑ i, ∑ j, e i j) + ·) Finset.sum_comm

lemma pair_perm (a : Fin n → Fin n → ℝ) (sym : ∀ i j, a i j = a j i)
    (σ : Equiv.Perm (Fin n)) :
    pairs (fun i j => a (σ i) (σ j)) = pairs a := by
  let b := fun i j => a (σ i) (σ j)
  have e : pairs b + pairs b = pairs a + pairs a := by
    rw [twice b (fun i j => sym _ _),twice a sym,
      ← Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else a i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else a (σ i) j)]
    simp only [b,EmbeddingLike.apply_eq_iff_eq]
  change pairs b = _
  linarith

lemma de_sym (X v : Points n) (i j) : edgeD X v i j = edgeD X v j i := by
  unfold edgeD
  rw [real_inner_comm (X j) (v i),real_inner_comm (v j) (X i),add_comm]

lemma de_add (X v u : Points n) (i j) :
    edgeD X (v+u) i j = edgeD X v i j + edgeD X u i j := by
  simp only [edgeD,Pi.add_apply,inner_add_left,inner_add_right]
  ring

def weight (X : Points n) (q : ℝ) (y : Points n) (i j : Fin n) :=
  if ⟪X i,X j⟫ = q then Real.exp (edgeD X y i j) else 0

lemma weight_sym (X : Points n) (q : ℝ) (y : Points n) (i j) :
    weight X q y i j = weight X q y j i := by
  unfold weight
  rw [de_sym X y i j,real_inner_comm (X j) (X i)]

def contact (X : Points n) (q : ℝ) (y : Points n) (i j : Fin n) :=
  if i < j ∧ ⟪X i,X j⟫ = q then Real.exp (edgeD X y i j) else 0

def work (X : Points n) (q : ℝ) (y v : Points n) :=
  ∑ i, ∑ j, contact X q y i j * edgeD X v i j

lemma work_pairs (X : Points n) (q : ℝ) (y v : Points n) :
    work X q y v = pairs (fun i j => weight X q y i j * edgeD X v i j) := by
  simp only [work,pairs,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [contact,weight,h]

lemma weight_pair_perm {u v : Points n} {σ : Equiv.Perm (Fin n)}
    (e : ∀ i j, edgeD X v i j = edgeD X u (σ i) (σ j))
    (m : ∀ i j, ⟪X i,X j⟫ = ⟪X (σ i),X (σ j)⟫) (q : ℝ) :
    ∀ i j, weight X q v i j = weight X q u (σ i) (σ j) := by
  intro i j
  unfold weight
  rw [e,m i j]

lemma fperm {v u : Points n} {σ : Equiv.Perm (Fin n)}
    (e : ∀ i j, edgeD X v i j = edgeD X u (σ i) (σ j))
    (m : ∀ i j, ⟪X i,X j⟫ = ⟪X (σ i),X (σ j)⟫) (f : ℝ → ℝ) :
    firstVar f X v = firstVar f X u := by
  let a i j := deriv f ⟪X i,X j⟫ * edgeD X u i j
  have h (i j) : a i j = a j i := by
    unfold a; rw [de_sym X u i j,real_inner_comm (X j) (X i)]
  change pairs (fun i j => deriv f ⟪X i,X j⟫ * edgeD X v i j) = pairs a
  rw [← pair_perm a h σ]
  apply congrArg pairs
  funext i j
  rw [m i j,e]

end Sphere.Proofs.M582Work
