/- The orthogonal projection in normal_lift adapts SphereWork/M584/Rotation.lean
   by @inertia42 (PR #842), 332c3d4824f4a1096ebdcfd6cfb86efc340433eb,
   CC BY-NC 4.0. -/
import SphereWork.M582.Stationary
import SphereWork.M582.Chart

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n d : ℕ} {X : Points n} {f : ℝ → ℝ}
  (e : Vec d ≃L[ℝ] sectionSpace X)

def coeff (q : ℝ) (u : Vec d) (a : Row n) :=
  if indexRow e q a 0 = 0 then (1:ℝ) * Real.exp (fderiv ℝ (indexRow e q a) 0 u) else 0

def lag (q : ℝ) (u : Vec d) (f : ℝ → ℝ) (v : Vec d) :=
  base e f v + ∑ i, coeff e q u ((Fintype.equivFin _).symm i) * localRow e q i v

lemma lag_reg (cx : Configuration X) (hf : ContDiff ℝ 3 f) (q u) :
    ContDiff ℝ 2 (lag e q u f) := by
  apply ContDiff.of_le (n := 3) _ (by decide)
  unfold lag
  exact (base_reg e cx hf).add (ContDiff.sum fun i _ =>
    contDiff_const.mul (index_reg e cx q _))

lemma normal_lift (sx : Centered X) {y : Points n}
    (ty : Tangent X y) (sy : Centered y) :
    ∃ u, Centered (e u).val ∧ ∀ i j, edgeD X (e u).val i j = edgeD X y i j := by
  obtain ⟨A,hA⟩ := project X y
  let w : Points n := fun i => y i - A.val (X i)
  have hw : normalSlice X w := by
    refine ⟨fun i => ?_,?_⟩
    · have z := A.property (X i) (X i)
      rw [real_inner_comm (X i)] at z
      change ⟪X i,y i - A.val (X i)⟫ = 0
      rw [inner_sub_right,ty i]
      linarith
    · rintro z ⟨B,b,a⟩
      simp only [a]
      exact hA ⟨B.toContinuousLinearMap,b⟩
  obtain ⟨u,h⟩ := e.surjective ⟨w,hw⟩
  refine ⟨u,?_⟩
  rw [h]
  change Centered w ∧ ∀ i j, edgeD X w i j = edgeD X y i j
  constructor
  · unfold Centered w
    rw [Finset.sum_sub_distrib,← map_sum,show (∑ i, X i) = 0 from sx,
      show (∑ i, y i) = 0 from sy,map_zero,sub_zero]
  · intro i j
    simp only [edgeD,w,inner_sub_left,inner_sub_right]
    linarith [A.property (X i) (X j)]

lemma lag_eq (cx : Configuration X) (sx : Centered X)
    (q : ℝ) {u : Vec d} (su : Centered (e u).val) {y : Points n}
    (de : ∀ i j, edgeD X (e u).val i j = edgeD X y i j) (f : ℝ → ℝ) (v : Vec d) :
    lag e q u f v = base e f v +
      ∑ i, ∑ j, contact X q y i j * (⟪chart e v i,chart e v j⟫ - q) := by
  have edge (i j : Fin n) : coeff e q u (.inl (i,j)) = contact X q y i j := by
    unfold coeff contact
    by_cases h : i < j
    · rw [edge_d e cx q i j h,de]
      simp [indexRow,row,h,sub_eq_zero]
    · simp [indexRow,row,h]
  have center (i : Fin n) : coeff e q u (.inr (.inl i)) = coeff e q u (.inr (.inr i)) := by
    unfold coeff
    obtain ⟨a,b⟩ := sum_d e cx sx q i u
    rw [a,b,show (∑ j, (e u).val j) = 0 from su]
    simp [indexRow,row,balance,show (∑ j, X j) = 0 from sx]
  unfold lag localRow
  rw [row_sum (fun a => coeff e q u a * indexRow e q a v)]
  have z : (∑ i, coeff e q u (.inr (.inl i)) * indexRow e q (.inr (.inl i)) v) +
      (∑ i, coeff e q u (.inr (.inr i)) * indexRow e q (.inr (.inr i)) v) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    simp [center i,indexRow,row]
  rw [z,add_zero]
  apply congrArg (base e f v + ·)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [edge]
  by_cases h : i < j <;> simp [contact,h,indexRow,row]

end Sphere.Proofs.M582Work
