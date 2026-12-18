/- See also the projection estimates by @rofmulc18k in
   SphereWork/M574/{ParityBounds,ProjectionBlock,SecondOrder}.lean (PR #835),
   cdf8e3369e88e0da2037335c947cab91e32b9586, CC BY-NC 4.0.
   Here one coordinatewise covariance estimate handles both the diagonal
   and the matched edges, with all estimates proved in this task. -/
import SphereWork.M575.Group

noncomputable section
namespace Sphere.Proofs.M575Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

def offset (Y : Points 8) := dist Y (parityProjection Y)

private lemma row_unit (u : UnitPoints Y) (k j) : ∑ a, row Y k j a ^ 2 = 1 := by
  simp only [row_sq]
  simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
    using (show ‖Y (idx k j)‖^2 = 1 from by rw [u,one_pow])

/-- The loss in the length of the signed sum is quadratic in the
distance from the normalized projection. -/
private lemma scale_error (u : UnitPoints Y) (h : Regular Y) (k) :
    |Real.sqrt (mass Y k) - 4| ≤ 6 * offset Y ^ 2 := by
  let S := ∑ j, ∑ a, (row Y k j a - mag Y k a)^2
  have hn : 0 ≤ S := by unfold S; positivity
  have hb : S ≤ 12 * offset Y ^ 2 := by
    have le (j : Fin 4) (a : Fin 3) : (row Y k j a - mag Y k a)^2 ≤ offset Y ^ 2 := by
      simpa only [sq_abs,offset] using pow_le_pow_left₀ (abs_nonneg _) (row_error Y k j a) 2
    calc
      _ ≤ ∑ _j : Fin 4, ∑ _a : Fin 3, (offset Y)^2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => le j a
      _ = _ := by simp; ring
  have dot : ∑ j, ∑ a, row Y k j a * mag Y k a = Real.sqrt (mass Y k) := by
    rw [Finset.sum_comm]
    have ht (a) : (∑ j, row Y k j a) = Real.sqrt (mass Y k) * mag Y k a := h.total_eq k a
    simp only [← Finset.sum_mul,ht,mul_assoc,← sq,mag_sq,
      ← Finset.mul_sum,h.parity_sum,mul_one]
  have e : S = 8 - 2 * Real.sqrt (mass Y k) := by
    have expand (j : Fin 4) (a : Fin 3) :
        (row Y k j a - mag Y k a)^2 =
          row Y k j a ^ 2 + mag Y k a ^ 2 - 2 * (row Y k j a * mag Y k a) := by ring
    simp only [S,expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,row_unit u,mag_sq,
      h.parity_sum,← Finset.mul_sum,dot]
    norm_num
  exact abs_le.mpr ⟨by linarith,by linarith [sq_nonneg (offset Y)]⟩

private lemma total_error (u : UnitPoints Y) (h : Regular Y) (k a) :
    |total Y k a - 4 * mag Y k a| ≤ 6 * offset Y ^ 2 := by
  rw [h.total_eq,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (h.mag_le k a)).trans (scale_error u h k)

/-- A single estimate works both for a diagonal entry of one class
and for any matched column product of two classes. -/
lemma covariance (u : UnitPoints Y) (h : Regular Y) (k l : Fin 2)
    (σ : Equiv.Perm (Fin 4)) (a : Fin 3) :
    |(∑ j, row Y k j a * row Y l (σ j) a) - 4 * (mag Y k a * mag Y l a)| ≤
      16 * (offset Y)^2 := by
  let x := mag Y k a
  let y := mag Y l a
  let f (j : Fin 4) := (row Y k j a - x) * (row Y l (σ j) a - y)
  have he : |∑ j, f j| ≤ 4 * (offset Y)^2 := by
    refine (Finset.abs_sum_le_sum_abs f _).trans ?_
    calc
      _ ≤ ∑ _j : Fin 4, (offset Y)^2 := by
        apply Finset.sum_le_sum
        intro j _
        unfold f
        rw [abs_mul,sq]
        exact mul_le_mul (row_error _ _ _ _) (row_error _ _ _ _) (abs_nonneg _) dist_nonneg
      _ = _ := by simp
  have ht : ∑ j, row Y l (σ j) a = total Y l a := Equiv.sum_comp σ (fun j => row Y l j a)
  have id : (∑ j, row Y k j a * row Y l (σ j) a) - 4 * (x * y) =
      (∑ j, f j) + (total Y k a - 4*x)*y + (total Y l a - 4*y)*x := by
    have ef (j : Fin 4) : f j =
        row Y k j a * row Y l (σ j) a - row Y k j a * y - row Y l (σ j) a * x + x*y := by
      unfold f
      ring
    simp only [ef,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,ht,
      show ∑ j, row Y k j a = total Y k a from rfl,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  change |(∑ j, row Y k j a * row Y l (σ j) a) - 4 * (x * y)| ≤ _
  rw [id]
  have e₁ : |(total Y k a - 4*x)*y| ≤ 6 * offset Y ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.mag_le l a)).trans (total_error u h k a)
  have e₂ : |(total Y l a - 4*y)*x| ≤ 6 * offset Y ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.mag_le k a)).trans (total_error u h l a)
  exact (abs_add_le _ _).trans (by linarith [abs_add_le (∑ j, f j) ((total Y k a - 4*x)*y)])

lemma diagonal (u : UnitPoints Y) (h : Regular Y) (a : Fin 3) :
    |(∑ i, Y i a ^ 2) - 8/3 - 4 * cubeA Y a| ≤ 32 * offset Y ^ 2 := by
  have e (k : Fin 2) :
      |(∑ j, (Y (idx k j) a)^2) - 4 * paritySq Y k a| ≤ 16 * offset Y ^ 2 := by
    simpa only [Equiv.refl_apply,← sq,row_sq,mag_sq] using covariance u h k k (Equiv.refl _) a
  rw [split_eight,Fin.sum_univ_two,cubeA]
  obtain ⟨l₀,r₀⟩ := abs_le.mp (e 0)
  obtain ⟨l₁,r₁⟩ := abs_le.mp (e 1)
  rw [abs_le]
  constructor <;> linarith

end Sphere.Proofs.M575Work
