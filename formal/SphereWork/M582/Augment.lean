import SphereWork.M582.Move

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X Y : Points n} {f : ℝ → ℝ} {q : ℝ}

abbrev Row (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n ⊕ Fin n)

def balance (X : Points n) (i : Fin n) : ℝ := ⟪X i,∑ j, X j⟫

/-- One row per ordered pair with an inactive constant below the diagonal.
    The last two blocks enforce zero sum, without choosing a preferred frame. -/
def row (q : ℝ) : Row n → Points n → ℝ
  | .inl (i,j), X => if i < j then ⟪X i,X j⟫ - q else -1
  | .inr (.inl i), X => balance X i
  | .inr (.inr i), X => -balance X i

def rows (q : ℝ) (i : Fin (Fintype.card (Row n))) : Points n → ℝ :=
  row q ((Fintype.equivFin _).symm i)

def aug (f : ℝ → ℝ) (q H : ℝ) : Points n → ℝ :=
  highPenalty (Energy (dot f)) (rows q) 1 H

def guardTerm (H : ℝ) (t : ℝ) := Real.exp (H*t) + Real.exp (H*(-t))

def offset (n : ℕ) (H : ℝ) :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then (0:ℝ) else Real.exp (H*(-1))

lemma row_sum (T : Row n → ℝ) :
    (∑ i, T ((Fintype.equivFin _).symm i)) =
      (∑ i, ∑ j, T (.inl (i,j))) +
        ((∑ i, T (.inr (.inl i))) + ∑ i, T (.inr (.inr i))) := by
  rw [Equiv.sum_comp,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sum_type]

lemma aug_eq (f : ℝ → ℝ) (q H : ℝ) (X : Points n) :
    aug f q H X = Energy (dot (cappedPot f q 1 H)) X +
      1/H * (offset n H + ∑ i, guardTerm H (balance X i)) := by
  unfold aug highPenalty rows
  rw [row_sum (fun a => Real.exp (H * row q a X))]
  have pair :
      (∑ i, ∑ j, Real.exp (H * row q (.inl (i,j)) X)) =
        (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          Real.exp (H * (⟪X i,X j⟫ - q))) + offset n H := by
    simp only [offset,Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [row,h]
  rw [pair]
  simp only [Energy,dot,cappedPot,guardTerm,row,Finset.sum_add_distrib,mul_add,
    ← Finset.mul_sum]
  ring

lemma centered_eq (f : ℝ → ℝ) (q H : ℝ) (h : Centered X) :
    aug f q H X = Energy (dot (cappedPot f q 1 H)) X +
      1/H * (offset n H + ∑ _i : Fin n, guardTerm H 0) := by
  rw [aug_eq]
  simp only [balance,show (∑ j, X j) = 0 from h,inner_zero_right]

lemma aug_shape (f : ℝ → ℝ) (q H : ℝ) (e : shape X = shape Y) :
    aug f q H X = aug f q H Y := by
  rw [aug_eq,aug_eq,energy_shape _ e]
  obtain ⟨Q,σ,eq⟩ := (shape_eq_iff _ _).mp e
  have b (i) : balance X i = balance Y (σ i) := by
    simp only [balance,eq,← map_sum,Q.inner_map_map,Equiv.sum_comp]
  rw [← Equiv.sum_comp σ (fun j => guardTerm H (balance Y j))]
  simp only [b]

lemma row_smooth (q : ℝ) (i : Row n) : ContDiff ℝ 3 (row q i) := by
  have e (i : Fin n) : ContDiff ℝ 3 (fun X : Points n => X i) :=
    contDiff_apply ℝ (fun _ : Fin n => E) i
  have b (i : Fin n) : ContDiff ℝ 3 (fun X : Points n => balance X i) :=
    (e i).inner ℝ (ContDiff.sum fun j _ => e j)
  rcases i with ⟨i,j⟩|i|i
  · change ContDiff ℝ 3 (fun X : Points n => if i < j then ⟪X i,X j⟫-q else -1)
    by_cases p : i < j
    · simp only [ite_eq_left p]; exact ((e i).inner ℝ (e j)).sub contDiff_const
    · simp only [ite_eq_right p]; exact contDiff_const
  · exact b i
  · exact (b i).neg

lemma base_smooth (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (fun X : Points n => Energy (dot f) X) := by
  unfold Energy dot
  have e (i : Fin n) : ContDiff ℝ 3 (fun X : Points n => X i) :=
    contDiff_apply ℝ (fun _ : Fin n => E) i
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => hf.comp ((e i).inner ℝ (e j))

lemma aug_smooth (hf : ContDiff ℝ 3 f) (q H : ℝ) :
    ContDiff ℝ 3 (aug (n := n) f q H) := by
  unfold aug highPenalty
  refine (base_smooth hf).add (contDiff_const.mul (ContDiff.sum fun i _ => ?_))
  exact (contDiff_const.mul (row_smooth q _)).exp

lemma feasible_iff (X : Points n) :
    (∀ i, rows q i X ≤ 0) ↔ MaxLe X q ∧ Centered X := by
  have eq : (∀ i, rows q i X ≤ 0) ↔ ∀ a, row q a X ≤ 0 :=
    ((Fintype.equivFin (Row n)).symm.surjective.forall (p := fun a => row q a X ≤ 0)).symm
  rw [eq]
  constructor
  · intro h
    refine ⟨fun i j ij => ?_,?_⟩
    · simpa [row,ij,sub_nonpos] using h (.inl (i,j))
    · have e (i : Fin n) : balance X i = 0 := by
        exact le_antisymm (h (.inr (.inl i))) (neg_nonpos.mp (h (.inr (.inr i))))
      unfold Centered
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [sum_inner]
      exact Finset.sum_eq_zero (fun i _ => e i)
  · rintro ⟨h,c⟩ (⟨i,j⟩|i|i)
    · by_cases p : i < j
      · simpa [row,p] using h i j p
      simp [row,p]
    · simp [row,balance,show (∑ j, X j) = 0 from c]
    · simp [row,balance,show (∑ j, X j) = 0 from c]

end Sphere.Proofs.M582Work
