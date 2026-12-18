import SphereTasks.Part5
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Walsh–Hadamard algebra for the cube parity decomposition

This module develops the finite Fourier algebra on the sign cube `{± 1}³`
indexed by `Fin 8` via `cubeSigns`.  The eight characters
`wchar m i = ∏ a, (if cubeSigns m a = -1 then cubeSigns i a else 1)`
form a symmetric orthogonal basis of `ℝ^(Fin 8)`.  We use it to express the
parity means `parityMean`, the squared coordinates `paritySq`, and the
quantities `cubeA`, `cubeD`, `frameError` and `moment` entering M574.

The main output is the exact identity
`frameError (parityProjection X) = 16 * ∑ a, (cubeA X a)^2`
and its moment consequence.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set Sphere Sphere.Tasks

namespace Sphere.Work.M574.Walsh

/-! ## Characters on the sign cube -/

/-- The Walsh–Hadamard character indexed by `m`, evaluated at vertex `i`. -/
def wchar (m i : Fin 8) : ℝ :=
  ∏ a : Fin 3, (if cubeSigns m a = -1 then cubeSigns i a else 1)

lemma wchar_eq_pm_one (m i : Fin 8) : wchar m i = 1 ∨ wchar m i = -1 := by
  fin_cases m <;> fin_cases i <;>
    norm_num [wchar, Fin.prod_univ_three, cubeSigns]

lemma wchar_sq (m i : Fin 8) : (wchar m i) ^ 2 = 1 := by
  fin_cases m <;> fin_cases i <;>
    norm_num [wchar, Fin.prod_univ_three, cubeSigns]

lemma wchar_sq' (m i : Fin 8) : wchar m i * wchar m i = 1 := by
  simpa [sq] using wchar_sq m i

lemma wchar_symm (m i : Fin 8) : wchar m i = wchar i m := by
  fin_cases m <;> fin_cases i <;>
    norm_num [wchar, Fin.prod_univ_three, cubeSigns]


/-- Row orthogonality of the Walsh–Hadamard matrix. -/
lemma wchar_orth (m n : Fin 8) :
    (∑ i : Fin 8, wchar m i * wchar n i) = if m = n then 8 else 0 := by
  fin_cases m <;> fin_cases n <;>
    simp [Fin.sum_univ_eight, wchar, Fin.prod_univ_three, cubeSigns] <;> norm_num

/-- Column orthogonality (equivalently `Hᵀ H = 8 I`). -/
lemma wchar_orth' (i j : Fin 8) :
    (∑ m : Fin 8, wchar m i * wchar m j) = if i = j then 8 else 0 := by
  simp_rw [wchar_symm]
  exact wchar_orth i j

/-- The character matrix is symmetric. -/
lemma wchar_invol (m i : Fin 8) :
    wchar m i = wchar i m := wchar_symm m i


/-! ## Fourier coefficients of an eight-point configuration -/

/-- Coordinatewise Walsh–Hadamard coefficient of a configuration. -/
def wcoef (X : Points 8) (m : Fin 8) (a : Fin 3) : ℝ :=
  ∑ i : Fin 8, wchar m i * X i a

/-- Euclidean inner product in coordinates. -/
lemma inner_coord3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply]
  ring

/-- Fourier inversion on `Fin 8`. -/
lemma wcoef_inversion (X : Points 8) (i : Fin 8) (a : Fin 3) :
    (1 / 8 : ℝ) * (∑ m : Fin 8, wchar m i * wcoef X m a) = X i a := by
  unfold wcoef
  have h1 : (∑ m : Fin 8, wchar m i * ∑ j : Fin 8, wchar m j * X j a) =
      ∑ j : Fin 8, (∑ m : Fin 8, wchar m i * wchar m j) * X j a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [h1]
  simp_rw [wchar_orth']
  have h2 : (∑ j : Fin 8, (if i = j then 8 else 0) * X j a) = 8 * X i a := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i ≠ j := fun h => hji h.symm
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h2]
  ring

/-- Parseval identity for the Walsh–Hadamard transform, coordinatewise. -/
lemma wcoef_parseval (X : Points 8) (a b : Fin 3) :
    (∑ i : Fin 8, X i a * X i b) =
      (1 / 8 : ℝ) * ∑ m : Fin 8, wcoef X m a * wcoef X m b := by
  unfold wcoef
  have h1 : (∑ m : Fin 8, (∑ i : Fin 8, wchar m i * X i a) *
        (∑ j : Fin 8, wchar m j * X j b)) =
      ∑ i : Fin 8, ∑ j : Fin 8,
        (∑ m : Fin 8, wchar m i * wchar m j) * (X i a * X j b) := by
    have hexp : ∀ m : Fin 8,
        (∑ i : Fin 8, wchar m i * X i a) * (∑ j : Fin 8, wchar m j * X j b) =
          ∑ i : Fin 8, ∑ j : Fin 8,
            (wchar m i * wchar m j) * (X i a * X j b) := by
      intro m
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
  rw [h1]
  simp_rw [wchar_orth']
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8,
        (if i = j then (8 : ℝ) else 0) * (X i a * X j b)) =
      8 * ∑ i : Fin 8, X i a * X i b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i ≠ j := fun h => hji h.symm
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h2]
  field_simp

/-- Parseval identity for Euclidean squared norms. -/
lemma wcoef_parseval_norm (X : Points 8) :
    (∑ i : Fin 8, ‖X i‖ ^ 2) =
      (1 / 8 : ℝ) * ∑ m : Fin 8, ∑ a : Fin 3, (wcoef X m a) ^ 2 := by
  have hinner : ∀ x : E, ‖x‖ ^ 2 = ∑ a : Fin 3, (x a) ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, inner_coord3]
    simp only [Fin.sum_univ_three]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hstep : ∀ a : Fin 3,
      (∑ i : Fin 8, (X i a) ^ 2) = (1 / 8 : ℝ) * ∑ m : Fin 8, (wcoef X m a) ^ 2 := by
    intro a
    have h := wcoef_parseval X a a
    have hsq : ∀ i : Fin 8, X i a * X i a = (X i a) ^ 2 := by intro i; ring
    simp_rw [hsq] at h
    have hsq2 : ∀ m : Fin 8, wcoef X m a * wcoef X m a = (wcoef X m a) ^ 2 := by
      intro m; ring
    simp_rw [hsq2] at h
    exact h
  simp_rw [hstep]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]


/-! ## Explicit characters and the parity means -/

lemma wchar_zero (i : Fin 8) : wchar 0 i = 1 := by
  fin_cases i <;> norm_num [wchar, Fin.prod_univ_three, cubeSigns]

lemma wchar_four (i : Fin 8) :
    wchar 4 i = if i.val < 4 then 1 else -1 := by
  fin_cases i <;> norm_num [wchar, Fin.prod_univ_three, cubeSigns]

/-- The character with a single `-1` in coordinate `a` is the coordinate sign. -/
lemma wchar_five_add (a : Fin 3) (i : Fin 8) :
    wchar ⟨5 + a.val, by omega⟩ i = cubeSigns i a := by
  fin_cases a <;> fin_cases i <;> norm_num [wchar, Fin.prod_univ_three, cubeSigns]

/-- The character with `-1` in the two coordinates different from `a` is the
parity sign times the coordinate sign. -/
lemma wchar_one_add (a : Fin 3) (i : Fin 8) :
    wchar ⟨1 + a.val, by omega⟩ i =
      (if i.val < 4 then (1 : ℝ) else -1) * cubeSigns i a := by
  fin_cases a <;> fin_cases i <;> norm_num [wchar, Fin.prod_univ_three, cubeSigns]

/-- Signed coordinate sum of one parity group (four points). -/
def parityMean (X : Points 8) (k : Fin 2) (a : Fin 3) : ℝ :=
  ∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * ringShift X k j a

/-- Squared norm of the signed parity mean vector. -/
def parityDen (X : Points 8) (k : Fin 2) : ℝ :=
  ∑ b : Fin 3, (parityMean X k b) ^ 2

lemma paritySq_eq_parityMean (X : Points 8) (k : Fin 2) (a : Fin 3) :
    paritySq X k a = (parityMean X k a) ^ 2 / parityDen X k := by
  rfl

lemma parityDen_nonneg (X : Points 8) (k : Fin 2) : 0 ≤ parityDen X k := by
  unfold parityDen
  exact Finset.sum_nonneg fun b _ => sq_nonneg _

/-- Fourier expression of the parity mean. -/
lemma parityMean_eq_wcoef (X : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean X k a =
      (1 / 2 : ℝ) * (wcoef X ⟨5 + a.val, by omega⟩ a +
        (-1 : ℝ) ^ k.val * wcoef X ⟨1 + a.val, by omega⟩ a) := by
  fin_cases k <;> fin_cases a <;>
    simp [parityMean, wcoef, wchar, ringShift, Fin.sum_univ_eight, Fin.sum_univ_four,
      Fin.prod_univ_three, cubeSigns] <;> norm_num <;> ring


/-! ## The parity projection in coordinates -/

lemma paritySq_nonneg (X : Points 8) (k : Fin 2) (a : Fin 3) :
    0 ≤ paritySq X k a := by
  unfold paritySq
  positivity

lemma parityProjection_coord (X : Points 8) (i : Fin 8) (a : Fin 3) :
    parityProjection X i a =
      cubeSigns i a *
        Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) := by
  fin_cases a <;> rfl

lemma sum_fin8_split (f : Fin 8 → ℝ) :
    (∑ i : Fin 8, f i) =
      (∑ j : Fin 4, f ⟨j.val, by omega⟩) +
      (∑ j : Fin 4, f ⟨4 + j.val, by omega⟩) := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

lemma sum_cubeSigns_group_orth (k : Fin 2) (a b : Fin 3) :
    (∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ b) = if a = b then 4 else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, cubeSigns] <;> norm_num

/-- Gram matrix of the parity projection in terms of `paritySq`. -/
lemma gram_parityProjection (X : Points 8) (a b : Fin 3) :
    (∑ i : Fin 8, parityProjection X i a * parityProjection X i b) =
      if a = b then 4 * (paritySq X 0 a + paritySq X 1 a) else 0 := by
  rw [sum_fin8_split]
  have h0 : (∑ j : Fin 4, parityProjection X ⟨j.val, by omega⟩ a *
        parityProjection X ⟨j.val, by omega⟩ b) =
      (Real.sqrt (paritySq X 0 a) * Real.sqrt (paritySq X 0 b)) *
        (∑ j : Fin 4, cubeSigns ⟨j.val, by omega⟩ a * cubeSigns ⟨j.val, by omega⟩ b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [parityProjection_coord, parityProjection_coord]
    have hlt : (⟨j.val, by omega⟩ : Fin 8).val < 4 := by simp
    simp [hlt]
    ring
  have h1 : (∑ j : Fin 4, parityProjection X ⟨4 + j.val, by omega⟩ a *
        parityProjection X ⟨4 + j.val, by omega⟩ b) =
      (Real.sqrt (paritySq X 1 a) * Real.sqrt (paritySq X 1 b)) *
        (∑ j : Fin 4, cubeSigns ⟨4 + j.val, by omega⟩ a * cubeSigns ⟨4 + j.val, by omega⟩ b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [parityProjection_coord, parityProjection_coord]
    have hlt : ¬ ((⟨4 + j.val, by omega⟩ : Fin 8).val < 4) := by simp
    simp [hlt]
    ring
  rw [h0, h1]
  have hsum0 : (∑ j : Fin 4, cubeSigns ⟨j.val, by omega⟩ a * cubeSigns ⟨j.val, by omega⟩ b) =
      if a = b then 4 else 0 := by
    simpa using sum_cubeSigns_group_orth 0 a b
  have hsum1 : (∑ j : Fin 4, cubeSigns ⟨4 + j.val, by omega⟩ a * cubeSigns ⟨4 + j.val, by omega⟩ b) =
      if a = b then 4 else 0 := by
    simpa using sum_cubeSigns_group_orth 1 a b
  rw [hsum0, hsum1]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Real.mul_self_sqrt (paritySq_nonneg X 0 a),
      Real.mul_self_sqrt (paritySq_nonneg X 1 a)]
    ring
  · simp [hab]


/-! ## Moment, frame error and parity identities -/

lemma cubeSigns_sq (i : Fin 8) (a : Fin 3) : (cubeSigns i a) ^ 2 = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [cubeSigns]

lemma cubeSigns_abs (i : Fin 8) (a : Fin 3) : |cubeSigns i a| = 1 := by
  have h := cubeSigns_sq i a
  rcases sq_eq_one_iff.mp h with h' | h' <;> simp [h']

lemma sum_sq_inner_eq (X : Points 8) (hX : UnitPoints X) :
    (∑ i : Fin 8, ∑ j : Fin 8, (⟪X i, X j⟫) ^ 2) = 8 + 2 * moment X 2 := by
  have hsym : ∀ i j : Fin 8, (⟪X i, X j⟫) ^ 2 = (⟪X j, X i⟫) ^ 2 := by
    intro i j
    rw [real_inner_comm]
  have hdiag : ∀ i : Fin 8, (⟪X i, X i⟫) ^ 2 = ‖X i‖ ^ 4 := by
    intro i
    rw [real_inner_self_eq_norm_sq]
    ring
  have hsplit : ∀ i : Fin 8,
      (∑ j : Fin 8, (⟪X i, X j⟫) ^ 2) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (⟪X i, X j⟫) ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i > j), (⟪X i, X j⟫) ^ 2) +
        (⟪X i, X i⟫) ^ 2 := by
    intro i
    have hpart : (Finset.univ : Finset (Fin 8)) =
        (Finset.univ.filter (fun j : Fin 8 => i < j)) ∪
        ((Finset.univ.filter (fun j : Fin 8 => i > j)) ∪ {i}) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and]
      rcases lt_trichotomy i j with h | h | h
      · simp [h]
      · subst h; simp
      · simp [h]
    conv_lhs => rw [hpart]
    rw [Finset.sum_union]
    · rw [Finset.sum_union]
      · rw [Finset.sum_singleton]; ring
      · apply Finset.disjoint_left.mpr
        intro j h1 h2
        simp only [Finset.mem_filter] at h1
        simp only [Finset.mem_singleton] at h2
        exact h1.2.ne h2
    · apply Finset.disjoint_left.mpr
      intro j h1 h2
      simp only [Finset.mem_filter] at h1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact absurd h2.2 (not_lt.mpr h1.2.le)
      · exact (ne_of_lt h1.2) h2.symm
  have hlower :
      (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i > j), (⟪X i, X j⟫) ^ 2) =
      (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (⟪X i, X j⟫) ^ 2) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp [h, hsym j i]
    · simp [h, not_lt.mp h]
  have htot : (∑ i : Fin 8, ∑ j : Fin 8, (⟪X i, X j⟫) ^ 2) =
      (∑ i : Fin 8, ((∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (⟪X i, X j⟫) ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i > j), (⟪X i, X j⟫) ^ 2))) +
        ∑ i : Fin 8, (⟪X i, X i⟫) ^ 2 := by
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
  have hm : moment X 2 =
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (⟪X i, X j⟫) ^ 2 := rfl
  have hdiagsum : (∑ i : Fin 8, (⟪X i, X i⟫) ^ 2) = 8 := by
    calc (∑ i : Fin 8, (⟪X i, X i⟫) ^ 2)
        = ∑ _i : Fin 8, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hdiag i, hX i]
          norm_num
      _ = 8 := by simp
  rw [htot, Finset.sum_add_distrib, hlower, hm, hdiagsum]
  ring

/-- `frameError` is the squared Frobenius distance of the frame matrix from
`(8/3) I`. -/
lemma frameError_eq_sum (X : Points 8) (hX : UnitPoints X) :
    frameError X =
      (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) - 64 / 3 := by
  have hexp : ∀ a b : Fin 3,
      ((∑ i : Fin 8, X i a * X i b) - (if a = b then (8 : ℝ) / 3 else 0)) ^ 2 =
        (∑ i : Fin 8, X i a * X i b) ^ 2 -
          2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b) +
          (if a = b then (8 : ℝ) / 3 else 0) ^ 2 := by
    intro a b; ring
  have hstep : frameError X =
      ∑ a : Fin 3, ∑ b : Fin 3,
        ((∑ i : Fin 8, X i a * X i b) ^ 2 -
          2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b) +
          (if a = b then (8 : ℝ) / 3 else 0) ^ 2) := by
    unfold frameError
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    exact hexp a b
  have hlin : (∑ a : Fin 3, ∑ b : Fin 3,
      2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b)) =
      (128 / 3 : ℝ) := by
    simp only [Fin.sum_univ_three]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    have htr : (∑ i : Fin 8, X i 0 * X i 0) + (∑ i : Fin 8, X i 1 * X i 1) +
        (∑ i : Fin 8, X i 2 * X i 2) = 8 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin 8, X i 0 * X i 0 + X i 1 * X i 1 + X i 2 * X i 2 = 1 := by
        intro i
        rw [← inner_coord3, real_inner_self_eq_norm_sq, hX i]
        norm_num
      simp [h1]
    nlinarith
  have hconst : (∑ a : Fin 3, ∑ b : Fin 3,
      (if a = b then (8 : ℝ) / 3 else 0) ^ 2) = (64 / 3 : ℝ) := by
    simp [Fin.sum_univ_three]
    norm_num
  rw [hstep]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hlin, hconst]
  ring

/-- Specialized `M122` second-moment identity for eight unit points. -/
lemma moment_two_eq_frameError (X : Points 8) (hX : UnitPoints X) :
    moment X 2 = 20 / 3 + frameError X / 2 := by
  have hdouble := sum_sq_inner_eq X hX
  have hfrob : (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) =
      (∑ i : Fin 8, ∑ j : Fin 8, (⟪X i, X j⟫) ^ 2) := by
    calc (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2)
        = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 8, ∑ j : Fin 8,
            (X i a * X i b) * (X j a * X j b) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ a : Fin 3, ∑ i : Fin 8, ∑ b : Fin 3, ∑ j : Fin 8,
            (X i a * X i b) * (X j a * X j b) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
      _ = ∑ a : Fin 3, ∑ i : Fin 8, ∑ j : Fin 8, ∑ b : Fin 3,
            (X i a * X i b) * (X j a * X j b) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 8, ∑ a : Fin 3, ∑ j : Fin 8, ∑ b : Fin 3,
            (X i a * X i b) * (X j a * X j b) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3,
            (X i a * X i b) * (X j a * X j b) := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, (⟪X i, X j⟫) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [inner_coord3, sq]
          simp only [Fin.sum_univ_three]
          ring
  have hfe := frameError_eq_sum X hX
  linarith

lemma sum_paritySq_eq_one (X : Points 8) (k : Fin 2) (h : parityDen X k ≠ 0) :
    (∑ a : Fin 3, paritySq X k a) = 1 := by
  simp only [paritySq_eq_parityMean, parityDen]
  rw [← Finset.sum_div]
  exact div_self h

lemma unitPoints_parityProjection (X : Points 8)
    (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    UnitPoints (parityProjection X) := by
  intro i
  have hcoord : ∀ a : Fin 3, (parityProjection X i a) ^ 2 =
      paritySq X (if i.val < 4 then 0 else 1) a := by
    intro a
    rw [parityProjection_coord, mul_pow, cubeSigns_sq, one_mul,
      Real.sq_sqrt (paritySq_nonneg X _ a)]
  have hn : ‖parityProjection X i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_coord3]
    have hsum : parityProjection X i 0 * parityProjection X i 0 +
        parityProjection X i 1 * parityProjection X i 1 +
        parityProjection X i 2 * parityProjection X i 2 =
        ∑ a : Fin 3, paritySq X (if i.val < 4 then 0 else 1) a := by
      simp only [Fin.sum_univ_three]
      simp only [← sq]
      simp only [hcoord]
    rw [hsum]
    split_ifs with hi
    · exact sum_paritySq_eq_one X 0 h0
    · exact sum_paritySq_eq_one X 1 h1
  nlinarith [norm_nonneg (parityProjection X i)]

/-- `frameError` of the parity projection is `16` times the squared norm of `cubeA`. -/
theorem frameError_parityProjection_eq (X : Points 8) :
    frameError (parityProjection X) = 16 * ∑ a : Fin 3, (cubeA X a) ^ 2 := by
  unfold frameError
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · rw [gram_parityProjection]
    simp only [↓reduceIte]
    have h : paritySq X 0 a + paritySq X 1 a = cubeA X a + 2 / 3 := by
      unfold cubeA
      ring
    rw [h]
    ring
  · intro b _ hba
    rw [gram_parityProjection]
    have hne : a ≠ b := fun h => hba h.symm
    simp [hne]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Second moment of the parity projection in terms of `cubeA`. -/
theorem moment_parityProjection_eq (X : Points 8)
    (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    moment (parityProjection X) 2 = 20 / 3 + 8 * ∑ a : Fin 3, (cubeA X a) ^ 2 := by
  have hX := unitPoints_parityProjection X h0 h1
  rw [moment_two_eq_frameError (parityProjection X) hX, frameError_parityProjection_eq]
  ring

/-- The two `cubeA`-sum and `cubeD`-sum identities. -/
lemma sum_cubeA_eq_zero (X : Points 8)
    (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    (∑ a : Fin 3, cubeA X a) = 0 := by
  simp only [cubeA, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [sum_paritySq_eq_one X 0 h0, sum_paritySq_eq_one X 1 h1]
  norm_num

lemma sum_cubeD_eq_zero (X : Points 8)
    (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    (∑ a : Fin 3, cubeD X a) = 0 := by
  simp only [cubeD, Finset.sum_sub_distrib]
  rw [sum_paritySq_eq_one X 0 h0, sum_paritySq_eq_one X 1 h1]
  norm_num

/-- Exact algebraic identity `d_i^2 + 4 u_i v_i = (a_i + 2/3)^2`. -/
lemma cubeD_sq_eq (X : Points 8) (a : Fin 3) :
    (cubeD X a) ^ 2 + 4 * paritySq X 0 a * paritySq X 1 a =
      (cubeA X a + 2 / 3) ^ 2 := by
  unfold cubeD cubeA
  ring


/-! ## Spectral characterizations -/

lemma cubeRep_coord (i : Fin 8) (a : Fin 3) :
    cubeRep i a = (1 / Real.sqrt 3) * cubeSigns i a := by
  fin_cases a <;> simp [cubeRep, xyz]

lemma wcoef_cubeRep (m : Fin 8) (a : Fin 3) :
    wcoef cubeRep m a =
      if m = ⟨5 + a.val, by omega⟩ then 8 / Real.sqrt 3 else 0 := by
  unfold wcoef
  have hterm : ∀ i : Fin 8, wchar m i * cubeRep i a =
      (1 / Real.sqrt 3) * (wchar m i * wchar ⟨5 + a.val, by omega⟩ i) := by
    intro i
    rw [cubeRep_coord]
    have h := wchar_five_add a i
    rw [← h]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, wchar_orth]
  by_cases hm : m = ⟨5 + a.val, by omega⟩
  · simp [hm]
    ring
  · simp [hm]

/-- `cubeSection` is equivalent to symmetry of the six nonconstant Walsh coefficients. -/
lemma cubeSection_iff_wcoef (X : Points 8) :
    cubeSection X ↔ ∀ a b : Fin 3,
      wcoef X ⟨5 + a.val, by omega⟩ b =
        wcoef X ⟨5 + b.val, by omega⟩ a := by
  unfold cubeSection wcoef
  constructor
  · intro h a b
    have h' := h a b
    simpa [wchar_five_add] using h'
  · intro h a b
    have h' := h a b
    simpa [wchar_five_add] using h'

lemma paritySq_zero_eq (X : Points 8) (a : Fin 3) :
    paritySq X 0 a = (cubeA X a + cubeD X a + 2 / 3) / 2 := by
  unfold cubeA cubeD
  ring

lemma paritySq_one_eq (X : Points 8) (a : Fin 3) :
    paritySq X 1 a = (cubeA X a - cubeD X a + 2 / 3) / 2 := by
  unfold cubeA cubeD
  ring

/-- If `∑ A = 0` and `∑ A² = 6`, then every component satisfies `A_i ≥ -2`. -/
lemma cubeA_ge_neg_two (A : Fin 3 → ℝ)
    (hsum : (∑ a : Fin 3, A a) = 0)
    (hsq : (∑ a : Fin 3, (A a) ^ 2) = 6) (a : Fin 3) : -2 ≤ A a := by
  fin_cases a
  · change -2 ≤ A 0
    simp [Fin.sum_univ_three] at hsum hsq
    have h : (A 1 + A 2) ^ 2 ≤ 2 * (A 1 ^ 2 + A 2 ^ 2) := by
      nlinarith [sq_nonneg (A 1 - A 2)]
    have h0 : A 0 = -(A 1 + A 2) := by linarith
    have h0sq : A 0 ^ 2 = (A 1 + A 2) ^ 2 := by rw [h0]; ring
    have hA0sq : A 0 ^ 2 ≤ 4 := by nlinarith [h, h0sq, hsq]
    nlinarith [sq_nonneg (A 0 + 2)]
  · change -2 ≤ A 1
    simp [Fin.sum_univ_three] at hsum hsq
    have h : (A 0 + A 2) ^ 2 ≤ 2 * (A 0 ^ 2 + A 2 ^ 2) := by
      nlinarith [sq_nonneg (A 0 - A 2)]
    have h1 : A 1 = -(A 0 + A 2) := by linarith
    have h1sq : A 1 ^ 2 = (A 0 + A 2) ^ 2 := by rw [h1]; ring
    have hA1sq : A 1 ^ 2 ≤ 4 := by nlinarith [h, h1sq, hsq]
    nlinarith [sq_nonneg (A 1 + 2)]
  · change -2 ≤ A 2
    simp [Fin.sum_univ_three] at hsum hsq
    have h : (A 0 + A 1) ^ 2 ≤ 2 * (A 0 ^ 2 + A 1 ^ 2) := by
      nlinarith [sq_nonneg (A 0 - A 1)]
    have h2 : A 2 = -(A 0 + A 1) := by linarith
    have h2sq : A 2 ^ 2 = (A 0 + A 1) ^ 2 := by rw [h2]; ring
    have hA2sq : A 2 ^ 2 ≤ 4 := by nlinarith [h, h2sq, hsq]
    nlinarith [sq_nonneg (A 2 + 2)]


/-! ## Walsh support of the parity projection -/

lemma wchar_four_mul_five_add (a : Fin 3) (i : Fin 8) :
    wchar 4 i * wchar ⟨5 + a.val, by omega⟩ i =
      wchar ⟨1 + a.val, by omega⟩ i := by
  fin_cases a <;> fin_cases i <;> norm_num [wchar, Fin.prod_univ_three, cubeSigns]

lemma parityDen_eq_wcoef (X : Points 8) (k : Fin 2) :
    parityDen X k = (1 / 4 : ℝ) * ∑ a : Fin 3,
      (wcoef X ⟨5 + a.val, by omega⟩ a +
        (-1 : ℝ) ^ k.val * wcoef X ⟨1 + a.val, by omega⟩ a) ^ 2 := by
  unfold parityDen
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [parityMean_eq_wcoef]
  ring

lemma parityProjection_eq_wchar_combo (X : Points 8) (a : Fin 3) (i : Fin 8) :
    parityProjection X i a =
      ((Real.sqrt (paritySq X 0 a) + Real.sqrt (paritySq X 1 a)) / 2) *
        wchar ⟨5 + a.val, by omega⟩ i +
      ((Real.sqrt (paritySq X 0 a) - Real.sqrt (paritySq X 1 a)) / 2) *
        wchar ⟨1 + a.val, by omega⟩ i := by
  rw [parityProjection_coord, wchar_five_add, wchar_one_add]
  by_cases hi : i.val < 4
  · simp [hi]
    ring
  · simp [hi]
    ring

lemma wcoef_parityProjection (X : Points 8) (m : Fin 8) (a : Fin 3) :
    wcoef (parityProjection X) m a =
      (if m = ⟨5 + a.val, by omega⟩ then
          4 * (Real.sqrt (paritySq X 0 a) + Real.sqrt (paritySq X 1 a))
       else if m = ⟨1 + a.val, by omega⟩ then
          4 * (Real.sqrt (paritySq X 0 a) - Real.sqrt (paritySq X 1 a))
       else 0) := by
  unfold wcoef
  have hsum : ∀ (α β : ℝ),
      (∑ i : Fin 8, wchar m i * (α * wchar ⟨5 + a.val, by omega⟩ i +
          β * wchar ⟨1 + a.val, by omega⟩ i)) =
        α * (∑ i : Fin 8, wchar m i * wchar ⟨5 + a.val, by omega⟩ i) +
          β * (∑ i : Fin 8, wchar m i * wchar ⟨1 + a.val, by omega⟩ i) := by
    intro α β
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [parityProjection_eq_wchar_combo, hsum, wchar_orth]
  have hne : (⟨5 + a.val, by omega⟩ : Fin 8) ≠ ⟨1 + a.val, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  by_cases hm5 : m = ⟨5 + a.val, by omega⟩
  · have hm1 : m ≠ ⟨1 + a.val, by omega⟩ := by
      intro h; exact hne (hm5.symm.trans h)
    simp [hm5, hm1]
    ring
  · by_cases hm1 : m = ⟨1 + a.val, by omega⟩
    · simp [hm5, hm1]
      ring
    · simp [hm5, hm1]


/-! ## Decomposition identities around the parity projection -/

lemma cubeSigns_mul_self (i : Fin 8) (a : Fin 3) : cubeSigns i a * cubeSigns i a = 1 := by
  simpa [sq] using cubeSigns_sq i a

lemma parityMean_sub (X Z : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean (fun i => X i - Z i) k a = parityMean X k a - parityMean Z k a := by
  unfold parityMean ringShift
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [PiLp.sub_apply]
  ring

lemma parityMean_parityProjection (X : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean (parityProjection X) k a = 4 * Real.sqrt (paritySq X k a) := by
  unfold parityMean
  have hterm : ∀ j : Fin 4,
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
        ringShift (parityProjection X) k j a = Real.sqrt (paritySq X k a) := by
    intro j
    have hr : ringShift (parityProjection X) k j a =
        parityProjection X ⟨4 * k.val + j.val, by omega⟩ a := rfl
    rw [hr, parityProjection_coord]
    have hif : (if (⟨4 * k.val + j.val, by omega⟩ : Fin 8).val < 4 then (0 : Fin 2) else 1) = k := by
      fin_cases k <;> simp
    rw [hif, ← mul_assoc, cubeSigns_mul_self, one_mul]
  simp_rw [hterm]
  simp [Fin.sum_univ_four]

lemma parityDen_parityProjection (X : Points 8) (k : Fin 2) :
    parityDen (parityProjection X) k = 16 * ∑ a : Fin 3, paritySq X k a := by
  unfold parityDen
  simp_rw [parityMean_parityProjection]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_pow, Real.sq_sqrt (paritySq_nonneg X k a)]
  norm_num

lemma paritySq_parityProjection (X : Points 8) (k : Fin 2) (h : parityDen X k ≠ 0)
    (a : Fin 3) :
    paritySq (parityProjection X) k a = paritySq X k a := by
  rw [paritySq_eq_parityMean, parityMean_parityProjection, parityDen_parityProjection]
  rw [sum_paritySq_eq_one X k h]
  rw [mul_pow, Real.sq_sqrt (paritySq_nonneg X k a)]
  norm_num

lemma cubeA_parityProjection (X : Points 8)
    (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    cubeA (parityProjection X) = cubeA X := by
  funext a
  unfold cubeA
  rw [paritySq_parityProjection X 0 h0, paritySq_parityProjection X 1 h1]

lemma cubeD_parityProjection (X : Points 8)
    (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    cubeD (parityProjection X) = cubeD X := by
  funext a
  unfold cubeD
  rw [paritySq_parityProjection X 0 h0, paritySq_parityProjection X 1 h1]

lemma norm_parityProjection_group (X : Points 8) (k : Fin 2) (hk : parityDen X k ≠ 0)
    (j : Fin 4) :
    ‖parityProjection X ⟨4 * k.val + j.val, by omega⟩‖ = 1 := by
  have hcoord : ∀ a : Fin 3,
      (parityProjection X ⟨4 * k.val + j.val, by omega⟩ a) ^ 2 = paritySq X k a := by
    intro a
    rw [parityProjection_coord]
    have hif : (if (⟨4 * k.val + j.val, by omega⟩ : Fin 8).val < 4 then (0 : Fin 2) else 1) = k := by
      fin_cases k <;> simp
    rw [hif, mul_pow, cubeSigns_sq, one_mul, Real.sq_sqrt (paritySq_nonneg X k a)]
  have hn : ‖parityProjection X ⟨4 * k.val + j.val, by omega⟩‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_coord3]
    calc parityProjection X ⟨4 * k.val + j.val, by omega⟩ 0 *
          parityProjection X ⟨4 * k.val + j.val, by omega⟩ 0 +
        parityProjection X ⟨4 * k.val + j.val, by omega⟩ 1 *
          parityProjection X ⟨4 * k.val + j.val, by omega⟩ 1 +
        parityProjection X ⟨4 * k.val + j.val, by omega⟩ 2 *
          parityProjection X ⟨4 * k.val + j.val, by omega⟩ 2
        = ∑ a : Fin 3, (parityProjection X ⟨4 * k.val + j.val, by omega⟩ a) ^ 2 := by
          simp only [Fin.sum_univ_three]
          ring
      _ = ∑ a : Fin 3, paritySq X k a := by
          apply Finset.sum_congr rfl
          intro a _
          exact hcoord a
      _ = 1 := sum_paritySq_eq_one X k hk
  nlinarith [norm_nonneg (parityProjection X ⟨4 * k.val + j.val, by omega⟩)]

lemma inner_parityProjection_sub_group (Y : Points 8) (hY : UnitPoints Y) (k : Fin 2)
    (hk : parityDen Y k ≠ 0) (j : Fin 4) :
    ⟪parityProjection Y ⟨4 * k.val + j.val, by omega⟩,
        Y ⟨4 * k.val + j.val, by omega⟩ -
          parityProjection Y ⟨4 * k.val + j.val, by omega⟩⟫ =
      -‖Y ⟨4 * k.val + j.val, by omega⟩ -
          parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2 / 2 := by
  set i : Fin 8 := ⟨4 * k.val + j.val, by omega⟩
  have hP := norm_parityProjection_group Y k hk j
  have hYj := hY i
  have hns := norm_sub_sq_real (parityProjection Y i) (Y i)
  rw [hP, hYj] at hns
  have hsym : ‖Y i - parityProjection Y i‖ = ‖parityProjection Y i - Y i‖ := by
    rw [norm_sub_rev]
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hP]
  rw [hsym]
  nlinarith


lemma parityMean_add (X Z : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean (fun i => X i + Z i) k a = parityMean X k a + parityMean Z k a := by
  unfold parityMean ringShift
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [PiLp.add_apply]
  ring

lemma sum_parityMean_mul_sub (Y : Points 8) (k : Fin 2) :
    (∑ a : Fin 3, parityMean (parityProjection Y) k a *
        parityMean (fun i => Y i - parityProjection Y i) k a)
      = 4 * (∑ j : Fin 4, ⟪parityProjection Y ⟨4 * k.val + j.val, by omega⟩,
          Y ⟨4 * k.val + j.val, by omega⟩ -
            parityProjection Y ⟨4 * k.val + j.val, by omega⟩⟫) := by
  have hPcoord : ∀ (j : Fin 4) (a : Fin 3),
      parityProjection Y ⟨4 * k.val + j.val, by omega⟩ a =
        cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * Real.sqrt (paritySq Y k a) := by
    intro j a
    rw [parityProjection_coord]
    have hif : (if (⟨4 * k.val + j.val, by omega⟩ : Fin 8).val < 4 then (0 : Fin 2) else 1) = k := by
      fin_cases k <;> simp
    rw [hif]
  have hterm : ∀ a : Fin 3,
      parityMean (parityProjection Y) k a *
        parityMean (fun i => Y i - parityProjection Y i) k a
      = 4 * ∑ j : Fin 4,
          (Real.sqrt (paritySq Y k a) * cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
            (ringShift Y k j a - ringShift (parityProjection Y) k j a)) := by
    intro a
    rw [parityMean_parityProjection, parityMean_sub, parityMean_parityProjection]
    have hPcoord_j : ∀ j : Fin 4, ringShift (parityProjection Y) k j a =
        cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * Real.sqrt (paritySq Y k a) := by
      intro j
      have hj := hPcoord j a
      simpa [ringShift] using hj
    unfold parityMean
    simp_rw [hPcoord_j]
    set r := Real.sqrt (paritySq Y k a)
    have hr : r ^ 2 = paritySq Y k a := Real.sq_sqrt (paritySq_nonneg Y k a)
    have hsqsum : (∑ x : Fin 4,
        (cubeSigns ⟨4 * k.val + x.val, by omega⟩ a) ^ 2) = 4 := by
      simp [Fin.sum_univ_four, cubeSigns_sq]
    have hR : (∑ x : Fin 4,
        r * cubeSigns ⟨4 * k.val + x.val, by omega⟩ a *
          (ringShift Y k x a -
            cubeSigns ⟨4 * k.val + x.val, by omega⟩ a * r)) =
        r * (∑ x : Fin 4,
          cubeSigns ⟨4 * k.val + x.val, by omega⟩ a * ringShift Y k x a) -
          r ^ 2 * (∑ x : Fin 4,
            (cubeSigns ⟨4 * k.val + x.val, by omega⟩ a) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hR, hsqsum]
    nlinarith [hr]
  calc (∑ a : Fin 3, parityMean (parityProjection Y) k a *
        parityMean (fun i => Y i - parityProjection Y i) k a)
      = ∑ a : Fin 3, 4 * ∑ j : Fin 4,
          (Real.sqrt (paritySq Y k a) * cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
            (ringShift Y k j a - ringShift (parityProjection Y) k j a)) :=
          Finset.sum_congr rfl (fun a _ => hterm a)
    _ = 4 * ∑ j : Fin 4, ∑ a : Fin 3,
          (Real.sqrt (paritySq Y k a) * cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
            (ringShift Y k j a - ringShift (parityProjection Y) k j a)) := by
          calc (∑ a : Fin 3, 4 * ∑ j : Fin 4,
                (Real.sqrt (paritySq Y k a) * cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
                  (ringShift Y k j a - ringShift (parityProjection Y) k j a)))
              = ∑ a : Fin 3, ∑ j : Fin 4,
                  4 * (Real.sqrt (paritySq Y k a) * cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
                    (ringShift Y k j a - ringShift (parityProjection Y) k j a)) := by
                apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
            _ = ∑ j : Fin 4, ∑ a : Fin 3,
                  4 * (Real.sqrt (paritySq Y k a) * cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
                    (ringShift Y k j a - ringShift (parityProjection Y) k j a)) :=
                Finset.sum_comm
            _ = 4 * ∑ j : Fin 4, ∑ a : Fin 3,
                  (Real.sqrt (paritySq Y k a) * cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
                    (ringShift Y k j a - ringShift (parityProjection Y) k j a)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                rw [Finset.mul_sum]
    _ = 4 * (∑ j : Fin 4, ⟪parityProjection Y ⟨4 * k.val + j.val, by omega⟩,
          Y ⟨4 * k.val + j.val, by omega⟩ -
            parityProjection Y ⟨4 * k.val + j.val, by omega⟩⟫) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [inner_coord3]
          simp only [Fin.sum_univ_three]
          simp only [PiLp.sub_apply, ringShift]
          rw [hPcoord j 0, hPcoord j 1, hPcoord j 2]
          ring


/-- Exact defect identity for the squared norm of a parity mean:
`parityDen Y k = 16 - 4 * sum_{j in group k} ||Y_j - P_j||^2 + ||parityMean (Y-P) k||^2`.
This is the quantitative source of the `O(||Y-P||^2)` expansion. -/
theorem parityDen_eq_defect (Y : Points 8) (hY : UnitPoints Y) (k : Fin 2)
    (hk : parityDen Y k ≠ 0) :
    parityDen Y k = 16 - 4 * (∑ j : Fin 4,
        ‖Y ⟨4 * k.val + j.val, by omega⟩ -
          parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) +
      ∑ a : Fin 3,
        (parityMean (fun i => Y i - parityProjection Y i) k a) ^ 2 := by
  set P := parityProjection Y
  set y : Points 8 := fun i => Y i - P i
  have hsplit : ∀ a : Fin 3, parityMean Y k a = parityMean P k a + parityMean y k a := by
    intro a
    have h := parityMean_add P y k a
    have hPY : (fun i => P i + y i) = Y := by funext i; simp [y]
    rw [hPY] at h
    exact h
  have hexp : parityDen Y k = ∑ a : Fin 3,
      ((parityMean P k a) ^ 2 + 2 * (parityMean P k a) * (parityMean y k a) +
        (parityMean y k a) ^ 2) := by
    unfold parityDen
    apply Finset.sum_congr rfl
    intro a _
    rw [hsplit a]
    ring
  have hPden : (∑ a : Fin 3, (parityMean P k a) ^ 2) = 16 := by
    have h := parityDen_parityProjection Y k
    rw [sum_paritySq_eq_one Y k hk] at h
    have h' : parityDen P k = 16 := by simpa [P] using h
    simpa [parityDen] using h'
  have hcross : (∑ a : Fin 3, parityMean P k a * parityMean y k a) =
      -2 * (∑ j : Fin 4, ‖Y ⟨4 * k.val + j.val, by omega⟩ -
          P ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) := by
    have h := sum_parityMean_mul_sub Y k
    have h' : (∑ a : Fin 3, parityMean P k a * parityMean y k a) =
        4 * (∑ j : Fin 4, ⟪P ⟨4 * k.val + j.val, by omega⟩,
          Y ⟨4 * k.val + j.val, by omega⟩ - P ⟨4 * k.val + j.val, by omega⟩⟫) := by
      simpa [P, y] using h
    rw [h']
    have hinner : ∀ j : Fin 4,
        ⟪P ⟨4 * k.val + j.val, by omega⟩,
          Y ⟨4 * k.val + j.val, by omega⟩ - P ⟨4 * k.val + j.val, by omega⟩⟫ =
        -‖Y ⟨4 * k.val + j.val, by omega⟩ - P ⟨4 * k.val + j.val, by omega⟩‖ ^ 2 / 2 := by
      intro j
      exact inner_parityProjection_sub_group Y hY k hk j
    simp_rw [hinner]
    have hsum : (∑ j : Fin 4, -‖Y ⟨4 * k.val + j.val, by omega⟩ -
          P ⟨4 * k.val + j.val, by omega⟩‖ ^ 2 / 2) =
        -(1 / 2) * ∑ j : Fin 4, ‖Y ⟨4 * k.val + j.val, by omega⟩ -
          P ⟨4 * k.val + j.val, by omega⟩‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    ring
  have hcross2 : (∑ x : Fin 3, 2 * parityMean P k x * parityMean y k x) =
      2 * (∑ x : Fin 3, parityMean P k x * parityMean y k x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, hPden, hcross2, hcross]
  ring


/-- Quantitative consequence of the defect identity: if every point of group `k` is
within `δ` of its parity projection, then `|√(parityDen Y k) - 4| ≤ 16 δ²`. -/
lemma abs_sqrt_parityDen_sub_four_le (Y : Points 8) (hY : UnitPoints Y) (k : Fin 2)
    (hk : parityDen Y k ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdist : ∀ j : Fin 4,
      ‖Y ⟨4 * k.val + j.val, by omega⟩ -
        parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ≤ δ) :
    |Real.sqrt (parityDen Y k) - 4| ≤ 16 * δ ^ 2 := by
  set y : Points 8 := fun i => Y i - parityProjection Y i
  have hdef := parityDen_eq_defect Y hY k hk
  have hS : (∑ j : Fin 4,
      ‖Y ⟨4 * k.val + j.val, by omega⟩ -
        parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) ≤ 4 * δ ^ 2 := by
    calc (∑ j : Fin 4, ‖Y ⟨4 * k.val + j.val, by omega⟩ -
          parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2)
        ≤ ∑ _j : Fin 4, δ ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          have h := hdist j
          have h0 : 0 ≤ ‖Y ⟨4 * k.val + j.val, by omega⟩ -
              parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ := norm_nonneg _
          nlinarith
      _ = 4 * δ ^ 2 := by simp
  have hMcoord : ∀ a : Fin 3, |parityMean y k a| ≤ 4 * δ := by
    intro a
    unfold parityMean
    calc |∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
          ringShift y k j a|
        ≤ ∑ j : Fin 4, |cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
            ringShift y k j a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 4, δ := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, cubeSigns_abs, one_mul]
          have hcoord : |ringShift y k j a| ≤ ‖ringShift y k j‖ := by
            have := PiLp.norm_apply_le (ringShift y k j) a
            simpa [Real.norm_eq_abs] using this
          have h := hdist j
          have hring : ‖ringShift y k j‖ = ‖Y ⟨4 * k.val + j.val, by omega⟩ -
              parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ := rfl
          exact le_trans hcoord (le_trans (le_of_eq hring) h)
      _ = 4 * δ := by simp
  have hM : (∑ a : Fin 3, (parityMean y k a) ^ 2) ≤ 48 * δ ^ 2 := by
    calc (∑ a : Fin 3, (parityMean y k a) ^ 2)
        ≤ ∑ _a : Fin 3, (4 * δ) ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          have h := hMcoord a
          nlinarith [sq_abs (parityMean y k a), abs_nonneg (parityMean y k a)]
      _ = 48 * δ ^ 2 := by simp; ring
  have hdiff : |parityDen Y k - 16| ≤ 64 * δ ^ 2 := by
    have hrew : parityDen Y k - 16 =
        -4 * (∑ j : Fin 4,
          ‖Y ⟨4 * k.val + j.val, by omega⟩ -
            parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) +
          ∑ a : Fin 3, (parityMean y k a) ^ 2 := by
      rw [hdef]
      ring
    rw [hrew]
    calc |-4 * (∑ j : Fin 4,
          ‖Y ⟨4 * k.val + j.val, by omega⟩ -
            parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) +
          ∑ a : Fin 3, (parityMean y k a) ^ 2|
        ≤ |-4 * (∑ j : Fin 4,
            ‖Y ⟨4 * k.val + j.val, by omega⟩ -
              parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2)| +
          |∑ a : Fin 3, (parityMean y k a) ^ 2| := abs_add_le _ _
      _ ≤ 4 * (4 * δ ^ 2) + 48 * δ ^ 2 := by
          have h1 : |-4 * (∑ j : Fin 4,
              ‖Y ⟨4 * k.val + j.val, by omega⟩ -
                parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2)| =
              4 * (∑ j : Fin 4,
                ‖Y ⟨4 * k.val + j.val, by omega⟩ -
                  parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
              abs_of_nonneg (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
          have h2 : |∑ a : Fin 3, (parityMean y k a) ^ 2| =
              ∑ a : Fin 3, (parityMean y k a) ^ 2 := by
            rw [abs_of_nonneg (Finset.sum_nonneg (fun a _ => sq_nonneg _))]
          rw [h1, h2]
          linarith
      _ = 64 * δ ^ 2 := by ring
  have hs : Real.sqrt (parityDen Y k) ^ 2 = parityDen Y k :=
    Real.sq_sqrt (parityDen_nonneg Y k)
  have hpos : 0 < Real.sqrt (parityDen Y k) + 4 := by
    have := Real.sqrt_nonneg (parityDen Y k); linarith
  have hfrac : Real.sqrt (parityDen Y k) - 4 =
      (parityDen Y k - 16) / (Real.sqrt (parityDen Y k) + 4) := by
    field_simp
    nlinarith [hs]
  rw [hfrac, abs_div, abs_of_pos hpos]
  have hden4 : (4 : ℝ) ≤ Real.sqrt (parityDen Y k) + 4 := by
    have := Real.sqrt_nonneg (parityDen Y k); linarith
  calc |parityDen Y k - 16| / (Real.sqrt (parityDen Y k) + 4)
      ≤ |parityDen Y k - 16| / 4 := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden4
    _ ≤ (64 * δ ^ 2) / 4 := by
        apply div_le_div_of_nonneg_right hdiff (by norm_num)
    _ = 16 * δ ^ 2 := by ring


/-! ## Cube edges and parity means of velocities -/

/-- Left endpoint of the `i`-th cube edge in coordinate direction `a`. -/
def walEdgeL (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩

/-- Right endpoint of the `i`-th cube edge in coordinate direction `a`. -/
def walEdgeR (a : Fin 3) (i : Fin 4) : Fin 8 :=
  ⟨4 + (i.val ^^^ (a.val + 1)) % 4, by omega⟩

lemma walEdgeR_sign (a : Fin 3) (i : Fin 4) (b : Fin 3) :
    cubeSigns (walEdgeR a i) b =
      (if b = a then (-1 : ℝ) else 1) * cubeSigns (walEdgeL i) b := by
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    norm_num [walEdgeL, walEdgeR, cubeSigns]

/-- The linear part of the four cube-edge inner products in direction `a`
equals a signed diagonal trace of the parity-mean matrix. -/
lemma sum_edge_cross_eq_parityMean (W : Points 8) (a : Fin 3) :
    (∑ i : Fin 4, (⟪W (walEdgeL i), cubeRep (walEdgeR a i)⟫ +
        ⟪cubeRep (walEdgeL i), W (walEdgeR a i)⟫)) =
      (1 / Real.sqrt 3) * ∑ b : Fin 3,
        (if b = a then (-1 : ℝ) else 1) *
          (parityMean W 0 b + parityMean W 1 b) := by
  fin_cases a <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_three, parityMean, ringShift,
      inner_coord3, cubeRep_coord, walEdgeL, walEdgeR, cubeSigns] <;>
    ring

/-- Vanishing of all parity means of a velocity makes the linear edge sum vanish. -/
lemma sum_edge_cross_eq_zero_of_parityMean_zero (W : Points 8) (a : Fin 3)
    (h : ∀ k : Fin 2, ∀ b : Fin 3, parityMean W k b = 0) :
    (∑ i : Fin 4, (⟪W (walEdgeL i), cubeRep (walEdgeR a i)⟫ +
        ⟪cubeRep (walEdgeL i), W (walEdgeR a i)⟫)) = 0 := by
  rw [sum_edge_cross_eq_parityMean]
  simp [h]

end Sphere.Work.M574.Walsh
