import SphereWork.M574.InputGeometry

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574
open Sphere Sphere.Tasks

lemma inner_coord3' (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, RCLike.inner_apply, mul_comm]

lemma norm_sq_eq_sum_coord3 (x : E) : ‖x‖ ^ 2 = ∑ a : Fin 3, (x a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord3']
  simp [Fin.sum_univ_three]
  ring

lemma frameError_nonneg (X : Points 8) : 0 ≤ frameError X := by
  unfold frameError
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma abs_inner_le_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |⟪x, y⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  simpa [hx, hy] using h

/-- For a symmetric kernel, twice the energy is the off-diagonal double sum. -/
lemma energy_add_self_eq_offdiag (K : E → E → ℝ) (sym : ∀ x y, K x y = K y x)
    (X : Points 8) :
    Energy K X + Energy K X =
      ∑ i : Fin 8, ∑ j : Fin 8, if i = j then 0 else K (X i) (X j) := by
  have alt : Energy K X =
      ∑ i : Fin 8, ∑ j : Fin 8, if j < i then K (X i) (X j) else 0 := by
    simp only [Energy, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [sym (X j) (X i)]
  conv => lhs; rhs; rw [alt]
  simp only [Energy, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp
  · simp [h, h.ne', not_lt.mpr h.le]

lemma sum_ite_ne_zero_eq_sum_erase {α : Type*} [Fintype α] [DecidableEq α]
    (i : α) (f : α → ℝ) :
    (∑ j : α, if i = j then (0 : ℝ) else f j) = ∑ j ∈ Finset.univ.erase i, f j := by
  have h1 : (∑ j : α, if i = j then (0 : ℝ) else f j) =
      ∑ j ∈ Finset.univ.filter (fun j => ¬ i = j), f j := by
    rw [Finset.sum_ite]
    simp
  have h2 : Finset.univ.filter (fun j : α => ¬ i = j) = Finset.univ.erase i := by
    ext j; simp [Finset.mem_erase, ne_comm]
  rw [h1, h2]

/-- Sum over ordered pairs of squared inner products equals `8 + 2 * moment X 2`. -/
lemma sum_sq_inner_eq_aux (X : Points 8) (hX : UnitPoints X) :
    (∑ i : Fin 8, ∑ j : Fin 8, (⟪X i, X j⟫) ^ 2) = 8 + 2 * moment X 2 := by
  have hsym : ∀ x y : E, (⟪x, y⟫) ^ 2 = (⟪y, x⟫) ^ 2 := by
    intro x y; rw [real_inner_comm]
  have h := energy_add_self_eq_offdiag (fun x y => (⟪x, y⟫) ^ 2) hsym X
  have hdiag : (∑ i : Fin 8, (⟪X i, X i⟫) ^ 2) = 8 := by
    calc
      (∑ i : Fin 8, (⟪X i, X i⟫) ^ 2) = ∑ i : Fin 8, (‖X i‖ ^ 2) ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; rw [real_inner_self_eq_norm_sq]
      _ = ∑ i : Fin 8, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro i _; rw [hX i]; norm_num
      _ = 8 := by simp
  have hmom : moment X 2 = Energy (fun x y : E => (⟪x, y⟫) ^ 2) X := by
    unfold moment Energy dot
    simp
  have hoff : (∑ i : Fin 8, ∑ j : Fin 8, if i = j then (0 : ℝ) else (⟪X i, X j⟫) ^ 2) =
      (∑ i : Fin 8, ∑ j : Fin 8, (⟪X i, X j⟫) ^ 2) - 8 := by
    have hsplit : ∀ i : Fin 8,
        (∑ j : Fin 8, (⟪X i, X j⟫) ^ 2) =
          (⟪X i, X i⟫) ^ 2 +
            (∑ j : Fin 8, if i = j then (0 : ℝ) else (⟪X i, X j⟫) ^ 2) := by
      intro i
      rw [sum_ite_ne_zero_eq_sum_erase i (fun j : Fin 8 => (⟪X i, X j⟫) ^ 2)]
      exact (Finset.add_sum_erase Finset.univ (fun j : Fin 8 => (⟪X i, X j⟫) ^ 2)
        (Finset.mem_univ i)).symm
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hdiag]
    ring
  rw [hmom]
  linarith [h, hoff]

/-- Coordinate expansion of the squared Frobenius norm of the frame matrix. -/
lemma sum_frame_coord_sq (X : Points 8) :
    (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) =
      ∑ i : Fin 8, ∑ j : Fin 8, (⟪X i, X j⟫) ^ 2 := by
  calc
    (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2)
        = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 8, ∑ j : Fin 8,
            (X i a * X i b) * (X j a * X j b) := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            rw [sq, Finset.sum_mul_sum]
    _ = ∑ a : Fin 3, ∑ i : Fin 8, ∑ b : Fin 3, ∑ j : Fin 8,
            (X i a * X i b) * (X j a * X j b) := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_comm]
    _ = ∑ i : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin 8,
            (X i a * X i b) * (X j a * X j b) := by
            rw [Finset.sum_comm]
    _ = ∑ i : Fin 8, ∑ a : Fin 3, ∑ j : Fin 8, ∑ b : Fin 3,
            (X i a * X i b) * (X j a * X j b) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_comm]
    _ = ∑ i : Fin 8, ∑ j : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3,
            (X i a * X i b) * (X j a * X j b) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
    _ = ∑ i : Fin 8, ∑ j : Fin 8, (⟪X i, X j⟫) ^ 2 := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            have hinner : ⟪X i, X j⟫ = ∑ a : Fin 3, X i a * X j a := by
              rw [inner_coord3', Fin.sum_univ_three]
            rw [hinner, sq, Finset.sum_mul_sum]
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            ring

lemma sum_trace_frame (X : Points 8) (hX : UnitPoints X) :
    (∑ a : Fin 3, ∑ i : Fin 8, X i a * X i a) = 8 := by
  have hswap : (∑ a : Fin 3, ∑ i : Fin 8, X i a * X i a) =
      ∑ i : Fin 8, ∑ a : Fin 3, (X i a) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro a _
    ring
  rw [hswap]
  calc
    (∑ i : Fin 8, ∑ a : Fin 3, (X i a) ^ 2) = ∑ i : Fin 8, ‖X i‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; rw [norm_sq_eq_sum_coord3]
    _ = ∑ i : Fin 8, (1 : ℝ) := by
      apply Finset.sum_congr rfl; intro i _; rw [hX i]; norm_num
    _ = 8 := by simp

lemma frameError_eq_sum_frame (X : Points 8) (hX : UnitPoints X) :
    frameError X =
      (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) - 64 / 3 := by
  unfold frameError
  have hterm : ∀ a b : Fin 3,
      ((∑ i : Fin 8, X i a * X i b) - (if a = b then ((8 : ℕ) : ℝ) / 3 else 0)) ^ 2 =
        (∑ i : Fin 8, X i a * X i b) ^ 2 -
          2 * (((8 : ℕ) : ℝ) / 3) * (if a = b then (∑ i : Fin 8, X i a * X i b) else 0) +
          (if a = b then (((8 : ℕ) : ℝ) / 3) ^ 2 else 0) := by
    intro a b
    split_ifs with hab
    · ring
    · ring
  have hrewrite :
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((∑ i : Fin 8, X i a * X i b) - (if a = b then ((8 : ℕ) : ℝ) / 3 else 0)) ^ 2) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        ((∑ i : Fin 8, X i a * X i b) ^ 2 -
          2 * (((8 : ℕ) : ℝ) / 3) * (if a = b then (∑ i : Fin 8, X i a * X i b) else 0) +
          (if a = b then (((8 : ℕ) : ℝ) / 3) ^ 2 else 0)) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    exact hterm a b
  rw [hrewrite]
  have hmiddle : (∑ a : Fin 3, ∑ b : Fin 3,
      2 * (((8 : ℕ) : ℝ) / 3) * (if a = b then (∑ i : Fin 8, X i a * X i b) else 0)) =
      2 * (((8 : ℕ) : ℝ) / 3) *
        (∑ a : Fin 3, ∑ b : Fin 3, if a = b then (∑ i : Fin 8, X i a * X i b) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
  have hdiag : (∑ a : Fin 3, ∑ b : Fin 3,
      if a = b then (∑ i : Fin 8, X i a * X i b) else 0) =
      ∑ a : Fin 3, ∑ i : Fin 8, X i a * X i a := by
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_ite_eq]
    simp
  have hconst : (∑ a : Fin 3, ∑ b : Fin 3,
      if a = b then (((8 : ℕ) : ℝ) / 3) ^ 2 else 0) = 64 / 3 := by
    calc
      (∑ a : Fin 3, ∑ b : Fin 3, if a = b then (((8 : ℕ) : ℝ) / 3) ^ 2 else 0)
          = ∑ a : Fin 3, (((8 : ℕ) : ℝ) / 3) ^ 2 := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_ite_eq]
            simp
      _ = 64 / 3 := by norm_num
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h3 := sum_trace_frame X hX
  rw [hmiddle, hdiag, hconst, h3]
  ring

/-- For unit eight-point configurations, the second moment is `20/3` plus half
the frame error. -/
theorem moment_two_eq_frameError {X : Points 8} (hX : UnitPoints X) :
    moment X 2 = (20 / 3 : ℝ) + frameError X / 2 := by
  have h1 := sum_sq_inner_eq_aux X hX
  have h2 := sum_frame_coord_sq X
  have h4 := frameError_eq_sum_frame X hX
  rw [h4, h2]
  linarith

lemma moment_two_ge_twenty_thirds {X : Points 8} (hX : UnitPoints X) :
    (20 / 3 : ℝ) ≤ moment X 2 := by
  rw [moment_two_eq_frameError hX]
  have h := frameError_nonneg X
  linarith

lemma moment_two_nonneg {X : Points 8} (hX : UnitPoints X) : 0 ≤ moment X 2 :=
  le_trans (by norm_num) (moment_two_ge_twenty_thirds hX)

/-- Upper bound `moment X 2 ≤ 28` for unit points. -/
lemma moment_two_le_twenty_eight {X : Points 8} (hX : UnitPoints X) :
    moment X 2 ≤ 28 := by
  unfold moment Energy dot
  calc
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (⟪X i, X j⟫) ^ 2)
        ≤ ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        have h := abs_inner_le_one (hX i) (hX j)
        have h2 : (⟪X i, X j⟫) ^ 2 ≤ 1 := by
          have hsq := (sq_le_sq₀ (abs_nonneg (⟪X i, X j⟫)) zero_le_one).mpr h
          simpa [sq_abs] using hsq
        exact h2
    _ = 28 := by
        have hcard : (∑ i : Fin 8,
            (Finset.univ.filter (fun j : Fin 8 => i < j)).card) = 28 := by decide
        have hsum : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1 : ℝ))
            = ((∑ i : Fin 8,
                (Finset.univ.filter (fun j : Fin 8 => i < j)).card : ℕ) : ℝ) := by
          push_cast
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum, hcard]
        norm_num

/-- Moment of order one: for centered unit points, the sum of pairwise inner
products is `-4`. -/
lemma moment_one_eq_neg_four {X : Points 8} (hX : UnitPoints X) (hC : Centered X) :
    moment X 1 = -4 := by
  have hsym : ∀ x y : E, ⟪x, y⟫ = ⟪y, x⟫ := fun x y => real_inner_comm _ _
  have h := energy_add_self_eq_offdiag (fun x y => ⟪x, y⟫) hsym X
  have hdiag : (∑ i : Fin 8, ⟪X i, X i⟫) = 8 := by
    calc
      (∑ i : Fin 8, ⟪X i, X i⟫) = ∑ i : Fin 8, ‖X i‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; rw [real_inner_self_eq_norm_sq]
      _ = ∑ i : Fin 8, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro i _; rw [hX i]; norm_num
      _ = 8 := by simp
  have hoff : (∑ i : Fin 8, ∑ j : Fin 8, if i = j then (0 : ℝ) else ⟪X i, X j⟫) =
      (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫) - 8 := by
    have hsplit : ∀ i : Fin 8,
        (∑ j : Fin 8, ⟪X i, X j⟫) =
          ⟪X i, X i⟫ +
            (∑ j : Fin 8, if i = j then (0 : ℝ) else ⟪X i, X j⟫) := by
      intro i
      rw [sum_ite_ne_zero_eq_sum_erase i (fun j : Fin 8 => ⟪X i, X j⟫)]
      exact (Finset.add_sum_erase Finset.univ (fun j : Fin 8 => ⟪X i, X j⟫)
        (Finset.mem_univ i)).symm
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hdiag]
    ring
  have hzero : (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫) = 0 := by
    have hC' : (∑ i : Fin 8, X i) = 0 := hC
    calc
      (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫)
          = ∑ i : Fin 8, ⟪X i, ∑ j : Fin 8, X j⟫ := by
              apply Finset.sum_congr rfl; intro i _
              rw [inner_sum]
      _ = ∑ i : Fin 8, ⟪X i, (0 : E)⟫ := by rw [hC']
      _ = 0 := by simp
  have hmom : moment X 1 = Energy (fun x y : E => ⟪x, y⟫) X := by
    unfold moment Energy dot
    simp
  rw [hmom]
  linarith

end Sphere.Work.M574
