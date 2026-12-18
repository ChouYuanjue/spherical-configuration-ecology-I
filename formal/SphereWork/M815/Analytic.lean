import SphereTasks.Part8AB
import SphereWork.M815.Gram
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# M815: finite exponential spectrum and invariance of the energy and penalties
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

/-- Continuous extension of a finite exponential spectrum to the whole line. -/
def extF {k : ℕ} (c : ℝ) (w lam : Fin k → ℝ) (t : ℝ) : ℝ :=
  c + ∑ j : Fin k, w j * Real.exp (lam j * t)

lemma finiteSpectrum_exists {f : ℝ → ℝ} {k : ℕ} (h : FiniteSpectrum f k) :
    0 < k ∧ ∃ (w lam : Fin k → ℝ) (c : ℝ),
      (∀ j, 0 < w j ∧ 0 < lam j) ∧
      ∀ t : ℝ, t < 1 → f t = extF c w lam t := by
  obtain ⟨hk, w, lam, c, hpos, hfeq⟩ := h
  refine ⟨hk, w, lam, c, hpos, fun t ht => ?_⟩
  rw [hfeq t ht]
  rfl

lemma extF_contDiff {k : ℕ} (c : ℝ) (w lam : Fin k → ℝ) :
    ContDiff ℝ ⊤ (extF c w lam) := by
  unfold extF
  refine contDiff_const.add ?_
  refine ContDiff.sum fun j _ => ?_
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

lemma extF_contDiff3 {k : ℕ} (c : ℝ) (w lam : Fin k → ℝ) :
    ContDiff ℝ 3 (extF c w lam) :=
  (extF_contDiff c w lam).of_le le_top

lemma iteratedDeriv_extF {k : ℕ} (c : ℝ) (w lam : Fin k → ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (extF c w lam) t =
      (if n = 0 then c else 0) + ∑ j : Fin k, w j * (lam j) ^ n * Real.exp (lam j * t) := by
  unfold extF
  cases n with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ n =>
    have hsum : iteratedDeriv (n + 1)
        (fun t : ℝ => ∑ j : Fin k, w j * Real.exp (lam j * t)) t =
        ∑ j : Fin k, w j * (lam j) ^ (n + 1) * Real.exp (lam j * t) := by
      rw [iteratedDeriv_fun_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
        ring
      · intro j _
        exact (contDiff_const.mul
          (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
    rw [show (fun t : ℝ => c + ∑ j : Fin k, w j * Real.exp (lam j * t)) =
        fun t => c + (fun t : ℝ => ∑ j : Fin k, w j * Real.exp (lam j * t)) t from rfl]
    rw [iteratedDeriv_const_add (by norm_num)]
    rw [hsum]
    simp

lemma iteratedDeriv_extF_pos {k : ℕ} (hk : 0 < k) (c : ℝ) (w lam : Fin k → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) (n : ℕ) (hn : 0 < n) (t : ℝ) :
    0 < iteratedDeriv n (extF c w lam) t := by
  rw [iteratedDeriv_extF]
  simp only [hn.ne', ite_false, zero_add]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  have hwj := hw j
  have hlj := hlam j
  have he := Real.exp_pos (lam j * t)
  positivity

/-- Inner products of distinct unit points are strictly less than one. -/
lemma inner_lt_one_of_unit_ne {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ⟪x, y⟫ < 1 := by
  have hle : |⟪x, y⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm x y
    rw [hx, hy, mul_one] at h
    exact h
  have hne1 : ⟪x, y⟫ ≠ 1 := by
    intro h1
    have hsq : ‖x - y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hx, hy, h1]
      norm_num
    have hzero : ‖x - y‖ = 0 := sq_eq_zero_iff.mp hsq
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp hzero))
  exact lt_of_le_of_ne (le_of_abs_le hle) hne1

lemma energy_eq_extF {f : ℝ → ℝ} {k : ℕ} {c : ℝ} {w lam : Fin k → ℝ}
    (hfeq : ∀ t : ℝ, t < 1 → f t = extF c w lam t)
    {X : Points 7} (hX : Configuration X) :
    Energy (dot f) X = Energy (dot (extF c w lam)) X := by
  unfold Energy dot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hne : X i ≠ X j := fun h => (ne_of_lt hij) (hX.1 h)
  have hlt : ⟪X i, X j⟫ < 1 := inner_lt_one_of_unit_ne (hX.2 i) (hX.2 j) hne
  rw [hfeq _ hlt]

lemma sum_perm {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (g : α → ℝ) :
    (∑ i, g (σ i)) = ∑ i, g i := Equiv.sum_comp σ g

/-- The energy splits as half of the ordered distinct-pair sum. -/
lemma energy_eq_half (F : ℝ → ℝ) (X : Points 7) :
    Energy (dot F) X = (1 / 2) * (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, F ⟪X i, X j⟫) := by
  have hsymm : ∀ i j : Fin 7, F ⟪X i, X j⟫ = F ⟪X j, X i⟫ := by
    intro i j
    rw [real_inner_comm]
  let E : ℝ := ∑ i : Fin 7, ∑ j : Fin 7, if i < j then F ⟪X i, X j⟫ else 0
  have hE : Energy (dot F) X = E := by
    unfold Energy dot
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
  have hrow (i : Fin 7) : ∑ j ∈ Finset.univ.erase i, F ⟪X i, X j⟫ =
      (∑ j : Fin 7, if i < j then F ⟪X i, X j⟫ else 0) +
      (∑ j : Fin 7, if j < i then F ⟪X i, X j⟫ else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · intro h
        have hne : j ≠ i := h.1
        rcases lt_or_gt_of_ne hne with h' | h'
        · right; exact h'
        · left; exact h'
      · rintro (h | h)
        · exact ⟨ne_of_gt h, trivial⟩
        · exact ⟨ne_of_lt h, trivial⟩
    · rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact (lt_asymm h1) h2
  have hEr : (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, F ⟪X i, X j⟫) =
      (∑ i : Fin 7, ∑ j : Fin 7, if i < j then F ⟪X i, X j⟫ else 0) +
      (∑ i : Fin 7, ∑ j : Fin 7, if j < i then F ⟪X i, X j⟫ else 0) := by
    calc (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, F ⟪X i, X j⟫)
        = ∑ i : Fin 7, ((∑ j : Fin 7, if i < j then F ⟪X i, X j⟫ else 0) +
            (∑ j : Fin 7, if j < i then F ⟪X i, X j⟫ else 0)) := by
          exact Finset.sum_congr rfl fun i _ => hrow i
      _ = _ := Finset.sum_add_distrib
  have hswap : (∑ i : Fin 7, ∑ j : Fin 7, if j < i then F ⟪X i, X j⟫ else 0) = E := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [h, hsymm j i]
    · simp [h]
  have hS : (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, F ⟪X i, X j⟫) = 2 * E := by
    rw [hEr, hswap, two_mul]
  rw [hE, hS]
  ring

/-- Energy is invariant under relabeling. -/
lemma energy_perm (F : ℝ → ℝ) (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    Energy (dot F) (fun i => X (σ i)) = Energy (dot F) X := by
  rw [energy_eq_half, energy_eq_half]
  congr 1
  have hto : (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, F ⟪X (σ i), X (σ j)⟫) =
      ∑ p : Fin 7 × Fin 7, if p.2 ≠ p.1 then F ⟪X (σ p.1), X (σ p.2)⟫ else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext j; simp [Finset.mem_erase]
  have hto' : (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, F ⟪X i, X j⟫) =
      ∑ p : Fin 7 × Fin 7, if p.2 ≠ p.1 then F ⟪X p.1, X p.2⟫ else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext j; simp [Finset.mem_erase]
  rw [hto, hto']
  rw [← Equiv.sum_comp (Equiv.prodCongr σ σ)
    (fun p : Fin 7 × Fin 7 => if p.2 ≠ p.1 then F ⟪X p.1, X p.2⟫ else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_apply]
  by_cases h : p.2 = p.1
  · simp [h]
  · have h' : σ p.2 ≠ σ p.1 := fun hh => h (σ.injective hh)
    simp [h, h']

/-- Energy is invariant under an ambient orthogonal map. -/
lemma energy_orth (F : ℝ → ℝ) (X : Points 7) (Q : O) :
    Energy (dot F) (fun i => Q (X i)) = Energy (dot F) X := by
  unfold Energy dot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Q.inner_map_map]

/-- Centroid norm is invariant under an orthogonal map and relabeling. -/
lemma centroid_norm_orth (X : Points 7) (Q : O) :
    ‖∑ i, Q (X i)‖ = ‖∑ i, X i‖ := by
  have hsum : ∑ i, Q (X i) = Q (∑ i, X i) := (map_sum Q (fun i => X i) Finset.univ).symm
  rw [hsum]
  exact Q.norm_map _

lemma centroid_norm_perm (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    ‖∑ i, X (σ i)‖ = ‖∑ i, X i‖ := by
  rw [Equiv.sum_comp σ X]

/-- Frame error in terms of the Gram matrix, without assuming unit norms. -/
lemma frameError_eq_sum_inner (X : Points 7) :
    frameError X = (∑ i : Fin 7, ∑ j : Fin 7, ⟪X i, X j⟫ ^ 2) -
      (14 / 3) * (∑ i : Fin 7, ‖X i‖ ^ 2) + 49 / 3 := by
  unfold frameError
  simp only [Nat.cast_ofNat]
  have h1 : ∀ a b : Fin 3,
      ((∑ i : Fin 7, X i a * X i b) - if a = b then (7 : ℝ) / 3 else 0) ^ 2 =
        (∑ i : Fin 7, X i a * X i b) ^ 2 -
          2 * (if a = b then (7 : ℝ) / 3 else 0) * (∑ i : Fin 7, X i a * X i b) +
          (if a = b then ((7 : ℝ) / 3) ^ 2 else 0) := by
    intro a b; split_ifs <;> ring
  have hsplit : (∑ a : Fin 3, ∑ b : Fin 3,
      ((∑ i : Fin 7, X i a * X i b) - if a = b then (7 : ℝ) / 3 else 0) ^ 2) =
      (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 7, X i a * X i b) ^ 2) -
      (∑ a : Fin 3, ∑ b : Fin 3,
        2 * (if a = b then (7 : ℝ) / 3 else 0) * (∑ i : Fin 7, X i a * X i b)) +
      (∑ a : Fin 3, ∑ b : Fin 3, if a = b then ((7 : ℝ) / 3) ^ 2 else 0) := by
    have hsub : ∀ a : Fin 3, (∑ b : Fin 3,
        ((∑ i : Fin 7, X i a * X i b) ^ 2 -
          2 * (if a = b then (7 : ℝ) / 3 else 0) * (∑ i : Fin 7, X i a * X i b) +
          (if a = b then ((7 : ℝ) / 3) ^ 2 else 0))) =
        (∑ b : Fin 3, (∑ i : Fin 7, X i a * X i b) ^ 2) -
        (∑ b : Fin 3, 2 * (if a = b then (7 : ℝ) / 3 else 0) * (∑ i : Fin 7, X i a * X i b)) +
        (∑ b : Fin 3, if a = b then ((7 : ℝ) / 3) ^ 2 else 0) := by
      intro a
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [h1, hsub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit]
  have hs1 : (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 7, X i a * X i b) ^ 2) =
      ∑ i : Fin 7, ∑ j : Fin 7, ⟪X i, X j⟫ ^ 2 := by
    have h_inner : ∀ i j : Fin 7, ⟪X i, X j⟫ ^ 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * (X j a * X j b) := by
      intro i j
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h_inner, sq, Finset.sum_mul, Finset.mul_sum]
    simp only [Fin.sum_univ_three]
    simp only [Finset.sum_add_distrib]
  have hs2 : (∑ a : Fin 3, ∑ b : Fin 3,
      2 * (if a = b then (7 : ℝ) / 3 else 0) * (∑ i : Fin 7, X i a * X i b)) =
      (14 / 3) * ∑ i : Fin 7, ‖X i‖ ^ 2 := by
    have hnorm : ∀ i : Fin 7, (∑ a : Fin 3, X i a * X i a) = ‖X i‖ ^ 2 := by
      intro i
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs, sq]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    calc (∑ a : Fin 3, 2 * ((7 : ℝ) / 3) * ∑ i : Fin 7, X i a * X i a)
        = 2 * ((7 : ℝ) / 3) * ∑ a : Fin 3, ∑ i : Fin 7, X i a * X i a := by
          rw [Finset.mul_sum]
      _ = 2 * ((7 : ℝ) / 3) * ∑ i : Fin 7, ∑ a : Fin 3, X i a * X i a := by
          rw [Finset.sum_comm]
      _ = 2 * ((7 : ℝ) / 3) * ∑ i : Fin 7, ‖X i‖ ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ => hnorm i
      _ = (14 / 3) * ∑ i : Fin 7, ‖X i‖ ^ 2 := by ring
  have hs3 : (∑ a : Fin 3, ∑ b : Fin 3, if a = b then ((7 : ℝ) / 3) ^ 2 else 0) = 49 / 3 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hs1, hs2, hs3]

lemma frameError_perm (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    frameError (fun i => X (σ i)) = frameError X := by
  rw [frameError_eq_sum_inner (fun i => X (σ i)), frameError_eq_sum_inner X]
  have h1 : (∑ i : Fin 7, ∑ j : Fin 7, ⟪(fun i => X (σ i)) i, (fun i => X (σ i)) j⟫ ^ 2) =
      ∑ i : Fin 7, ∑ j : Fin 7, ⟪X i, X j⟫ ^ 2 := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin 7, ⟪X i, X j⟫ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ (fun j => ⟪X (σ i), X j⟫ ^ 2)]
  have h2 : (∑ i : Fin 7, ‖(fun i => X (σ i)) i‖ ^ 2) =
      ∑ i : Fin 7, ‖X i‖ ^ 2 := by
    exact Equiv.sum_comp σ (fun i => ‖X i‖ ^ 2)
  rw [h1, h2]

lemma frameError_orth (X : Points 7) (Q : O) :
    frameError (fun i => Q (X i)) = frameError X := by
  rw [frameError_eq_sum_inner (fun i => Q (X i)), frameError_eq_sum_inner X]
  have h1 : (∑ i : Fin 7, ∑ j : Fin 7, ⟪Q (X i), Q (X j)⟫ ^ 2) =
      ∑ i : Fin 7, ∑ j : Fin 7, ⟪X i, X j⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Q.inner_map_map]
  have h2 : (∑ i : Fin 7, ‖Q (X i)‖ ^ 2) = ∑ i : Fin 7, ‖X i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Q.norm_map]
  rw [h1, h2]

end Sphere.Work.M815
