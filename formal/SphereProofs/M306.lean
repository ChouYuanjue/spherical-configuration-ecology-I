import SphereTasks.Part3
import Mathlib.Analysis.Matrix.Spectrum

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M306Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma span_repr_orthonormal (u : Fin 3 → E) (hu : Orthonormal ℝ u)
    (x : E) : x = ∑ a : Fin 3, ⟪u a, x⟫ • u a := by
  have hfull : Submodule.span ℝ (Set.range u) = ⊤ := by
    have hli := hu.linearIndependent
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact Submodule.eq_top_of_finrank_eq (hdim.trans finrank_euclideanSpace_fin.symm)
  have hx : x ∈ Submodule.span ℝ (Set.range u) := by rw [hfull]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    rw [Finset.sum_eq_single a]
    · have haa := (orthonormal_iff_ite.mp hu) a a
      simp only [↓reduceIte] at haa
      rw [haa, one_smul]
    · intro b _ hba
      have hba' := (orthonormal_iff_ite.mp hu) b a
      simp only [hba, ↓reduceIte] at hba'
      rw [hba', zero_smul]
    · simp
  · simp
  · intro x y _ _ ihx ihy
    simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
    conv_lhs => rw [ihx, ihy]
  · intro r x _ ihx
    simp_rw [inner_smul_right, mul_smul, ← Finset.smul_sum]
    conv_lhs => rw [ihx]

private lemma norm_sq_of_orthonormal (u : Fin 3 → E) (hu : Orthonormal ℝ u)
    (x : E) : ‖x‖ ^ 2 = ∑ a : Fin 3, ⟪x, u a⟫ ^ 2 := by
  have hrep := span_repr_orthonormal u hu x
  have hl : ⟪∑ a : Fin 3, ⟪u a, x⟫ • u a, x⟫ = ∑ a : Fin 3, ⟪x, u a⟫ ^ 2 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_smul_left, conj_trivial, real_inner_comm (u a) x, sq]
  calc ‖x‖ ^ 2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
    _ = ⟪∑ a : Fin 3, ⟪u a, x⟫ • u a, x⟫ := congrArg (fun y : E => ⟪y, x⟫) hrep
    _ = ∑ a : Fin 3, ⟪x, u a⟫ ^ 2 := hl

private lemma find_spectral_indices (lam : Fin 3 → ℝ)
    (hsum : lam 0 + lam 1 + lam 2 = 0)
    (hzero : ∃ k0 : Fin 3, lam k0 = 0)
    (hne : ∃ k1 : Fin 3, lam k1 ≠ 0) :
    ∃ k0 p q : Fin 3, k0 ≠ p ∧ k0 ≠ q ∧ p ≠ q ∧
      lam k0 = 0 ∧ 0 < lam p ∧ lam q = -lam p := by
  rcases hzero with ⟨k0, hk0⟩
  rcases hne with ⟨k1, hk1⟩
  fin_cases k0 <;> fin_cases k1 <;> simp at hk0 hk1
  · exact absurd hk0 hk1
  · rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · exact ⟨0, 2, 1, by decide, by decide, by decide, hk0, by linarith, by linarith⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, hk0, hgt, by linarith⟩
  · rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · exact ⟨0, 1, 2, by decide, by decide, by decide, hk0, by linarith, by linarith⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, hk0, hgt, by linarith⟩
  · rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · exact ⟨1, 2, 0, by decide, by decide, by decide, hk0, by linarith, by linarith⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, hk0, hgt, by linarith⟩
  · exact absurd hk0 hk1
  · rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · exact ⟨1, 0, 2, by decide, by decide, by decide, hk0, by linarith, by linarith⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, hk0, hgt, by linarith⟩
  · rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · exact ⟨2, 1, 0, by decide, by decide, by decide, hk0, by linarith, by linarith⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, hk0, hgt, by linarith⟩
  · rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · exact ⟨2, 0, 1, by decide, by decide, by decide, hk0, by linarith, by linarith⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, hk0, hgt, by linarith⟩
  · exact absurd hk0 hk1

private noncomputable def mkOrthEquiv (w : Fin 3 → E) (hw : Orthonormal ℝ w) : O :=
  let L : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 (fun a : Fin 3 => ⟪x, w a⟫)
      map_add' := fun x y => by ext a; simp [inner_add_left]
      map_smul' := fun c x => by ext a; simp [inner_smul_left] }
  let Linv : E →ₗ[ℝ] E :=
    { toFun := fun y => ∑ a : Fin 3, y.ofLp a • w a
      map_add' := fun y z => by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact mul_smul c (y.ofLp a) (w a) }
  have hleft : ∀ x : E, Linv (L x) = x := by
    intro x
    have hrep := span_repr_orthonormal w hw x
    have hl : Linv (L x) = ∑ a : Fin 3, ⟪w a, x⟫ • w a := by
      change ∑ a : Fin 3, ⟪x, w a⟫ • w a = ∑ a : Fin 3, ⟪w a, x⟫ • w a
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [real_inner_comm]
    rw [hl]
    exact hrep.symm
  have hright : ∀ y : E, L (Linv y) = y := by
    intro y
    ext a
    simp only [L, Linv, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_smul_left,
      conj_trivial]
    rw [Finset.sum_eq_single a]
    · have haa := (orthonormal_iff_ite.mp hw) a a
      simp only [↓reduceIte] at haa
      rw [haa, mul_one]
    · intro b _ hba
      have hba' := (orthonormal_iff_ite.mp hw) b a
      simp only [hba, ↓reduceIte] at hba'
      rw [hba', mul_zero]
    · simp
  have hnorm : ∀ x : E, ‖L x‖ = ‖x‖ := by
    intro x
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ‖L x‖ ^ 2 = ∑ a : Fin 3, ⟪x, w a⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
        refine Finset.sum_congr rfl fun a _ => (sq _).symm
      rw [h1, norm_sq_of_orthonormal w hw x]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  { toLinearEquiv := LinearEquiv.ofLinearMap L Linv (LinearMap.ext hright) (LinearMap.ext hleft)
    norm_map' := hnorm }

private lemma dir_moments {n : ℕ} (X : Points n) (hunit : UnitPoints X)
    (hdes : IsDesign2 X) (h3 : thirdZero X) (v : E) (hv : ‖v‖ = 1) :
    (∑ i : Fin n, ⟪X i, v⟫ = 0) ∧
    (∑ i : Fin n, ⟪X i, v⟫ ^ 2 = (n : ℝ) / 3) ∧
    (∑ i : Fin n, ⟪X i, v⟫ ^ 3 = 0) ∧
    (∀ i : Fin n, ⟪X i, v⟫ ^ 2 ≤ 1) := by
  rcases hdes with ⟨hcent, hdes2⟩
  have hv_sq : ∑ a : Fin 3, v.ofLp a ^ 2 = 1 := by
    have hv2 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3] at hv2
    calc ∑ a : Fin 3, v.ofLp a ^ 2 = ∑ a : Fin 3, v.ofLp a * v.ofLp a :=
          Finset.sum_congr rfl fun a _ => sq _
      _ = 1 := hv2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sum_inner, hcent, inner_zero_left]
  · have h1 : ∀ i : Fin n, ⟪X i, v⟫ ^ 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, v.ofLp a * v.ofLp b * ((X i).ofLp a * (X i).ofLp b) := by
      intro i
      rw [inner_eq_sum_fin3, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : (∑ a : Fin 3, ∑ i : Fin n, ∑ b : Fin 3,
        v.ofLp a * v.ofLp b * ((X i).ofLp a * (X i).ofLp b)) =
        ∑ a : Fin 3, ∑ b : Fin 3, v.ofLp a * v.ofLp b * (∑ i : Fin n, (X i).ofLp a * (X i).ofLp b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
    rw [h2]
    have h4 : (∑ a : Fin 3, ∑ b : Fin 3,
        v.ofLp a * v.ofLp b * (∑ i : Fin n, (X i).ofLp a * (X i).ofLp b)) =
        ((n : ℝ) / 3) * ∑ a : Fin 3, v.ofLp a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [hdes2 a a]; ring
      · intro b _ hba; simp [hdes2 a b, hba.symm]
      · simp
    rw [h4, hv_sq, mul_one]
  · have h1 : ∀ i : Fin n, ⟪X i, v⟫ ^ 3 =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          v.ofLp a * v.ofLp b * v.ofLp c * ((X i).ofLp a * (X i).ofLp b * (X i).ofLp c) := by
      intro i
      have hsq : ⟪X i, v⟫ ^ 2 =
          ∑ a : Fin 3, ∑ b : Fin 3, v.ofLp a * v.ofLp b * ((X i).ofLp a * (X i).ofLp b) := by
        rw [inner_eq_sum_fin3, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      calc ⟪X i, v⟫ ^ 3 = ⟪X i, v⟫ ^ 2 * ⟪X i, v⟫ := by ring
        _ = (∑ a : Fin 3, ∑ b : Fin 3, v.ofLp a * v.ofLp b * ((X i).ofLp a * (X i).ofLp b)) *
              (∑ c : Fin 3, (X i).ofLp c * v.ofLp c) := by rw [hsq, inner_eq_sum_fin3]
        _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
              v.ofLp a * v.ofLp b * v.ofLp c * ((X i).ofLp a * (X i).ofLp b * (X i).ofLp c) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum, h3 a b c, mul_zero]
  · intro i
    have h := real_inner_mul_inner_self_le (X i) v
    have hxi : ⟪X i, X i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
    have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    rw [hxi, hvv, mul_one] at h
    linarith

private lemma support_card_ge_four {n : ℕ} (hn : n = 7 ∨ n = 8) (f : Fin n → ℝ)
    (hf1 : ∑ i : Fin n, f i = 0) (hf2 : ∑ i : Fin n, f i ^ 2 = (n : ℝ) / 3)
    (hf3 : ∑ i : Fin n, f i ^ 3 = 0) (hfb : ∀ i : Fin n, f i ^ 2 ≤ 1) :
    4 ≤ (Finset.univ.filter (fun i : Fin n => f i ≠ 0)).card := by
  let S := Finset.univ.filter (fun i : Fin n => f i ≠ 0)
  have hS1 : ∑ i ∈ S, f i = 0 := by
    rw [← hf1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simpa [S] using hi
  have hS2 : ∑ i ∈ S, f i ^ 2 = (n : ℝ) / 3 := by
    rw [← hf2]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have h0 : f i = 0 := by simpa [S] using hi
    rw [h0, zero_pow (by decide)]
  have hS3 : ∑ i ∈ S, f i ^ 3 = 0 := by
    rw [← hf3]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have h0 : f i = 0 := by simpa [S] using hi
    rw [h0, zero_pow (by decide)]
  by_contra hlt
  have hlt' : S.card < 4 := Nat.lt_of_not_le hlt
  have hle3 : S.card ≤ 3 := Nat.lt_succ_iff.mp hlt'
  rcases Nat.eq_or_lt_of_le hle3 with h3 | hlt3
  · obtain ⟨a, b, c, hab, hac, hbc, hS_eq⟩ := Finset.card_eq_three.mp h3
    rw [hS_eq] at hS1 hS3
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hS1 hS3
    have ha_ne : f a ≠ 0 := (Finset.mem_filter.mp (hS_eq ▸ by simp : a ∈ S)).2
    have hb_ne : f b ≠ 0 := (Finset.mem_filter.mp (hS_eq ▸ by simp : b ∈ S)).2
    have hc_ne : f c ≠ 0 := (Finset.mem_filter.mp (hS_eq ▸ by simp : c ∈ S)).2
    have hprod : 3 * f a * f b * f c = 0 := by
      linear_combination hS3 - (f a ^ 2 + f b ^ 2 + f c ^ 2 - f a * f b - f b * f c - f c * f a) * hS1
    have hnz : 3 * f a * f b * f c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) hb_ne) hc_ne
    exact hnz hprod
  · have hle2 : (S.card : ℝ) ≤ 2 := by
      have : S.card ≤ 2 := Nat.lt_succ_iff.mp hlt3
      exact_mod_cast this
    have hsum_le : ∑ i ∈ S, f i ^ 2 ≤ (S.card : ℝ) := by
      calc ∑ i ∈ S, f i ^ 2 ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => hfb i
        _ = (S.card : ℝ) := by simp
    have h73 : (7 / 3 : ℝ) ≤ (n : ℝ) / 3 := by
      rcases hn with rfl | rfl <;> norm_num
    linarith

private lemma univ_fin3_eq_triple (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide

private lemma orthonormal_rot45 (u0 u1 u2 : E) (s : ℝ) (hs : s ^ 2 = 2)
    (h00 : ⟪u0, u0⟫ = 1) (h11 : ⟪u1, u1⟫ = 1) (h22 : ⟪u2, u2⟫ = 1)
    (h01 : ⟪u0, u1⟫ = 0) (h02 : ⟪u0, u2⟫ = 0) (h12 : ⟪u1, u2⟫ = 0) :
    Orthonormal ℝ ![s⁻¹ • (u0 + u1), s⁻¹ • (u0 - u1), u2] := by
  have h10 : ⟪u1, u0⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪u2, u0⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪u2, u1⟫ = 0 := by rw [real_inner_comm]; exact h12
  let w : Fin 3 → E := ![s⁻¹ • (u0 + u1), s⁻¹ • (u0 - u1), u2]
  have hw0 : w 0 = s⁻¹ • (u0 + u1) := rfl
  have hw1 : w 1 = s⁻¹ • (u0 - u1) := rfl
  have hw2 : w 2 = u2 := rfl
  have hdiag_plus : s⁻¹ * s⁻¹ * ((1 + 0) + (0 + 1)) = 1 := by
    calc s⁻¹ * s⁻¹ * ((1 + 0) + (0 + 1)) = 2 * (s ^ 2)⁻¹ := by ring
      _ = 2 * (2 : ℝ)⁻¹ := by rw [hs]
      _ = 1 := by norm_num
  have hdiag_minus : s⁻¹ * s⁻¹ * ((1 - 0) - (0 - 1)) = 1 := by
    calc s⁻¹ * s⁻¹ * ((1 - 0) - (0 - 1)) = 2 * (s ^ 2)⁻¹ := by ring
      _ = 2 * (2 : ℝ)⁻¹ := by rw [hs]
      _ = 1 := by norm_num
  have h00' : ⟪w 0, w 0⟫ = 1 := by
    rw [hw0]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      conj_trivial, h00, h11, h01, h10]
    calc s⁻¹ * (s⁻¹ * (1 + 0) + s⁻¹ * (0 + 1)) = s⁻¹ * s⁻¹ * (1 + 0 + (0 + 1)) := by ring
      _ = 1 := hdiag_plus
  have h11' : ⟪w 1, w 1⟫ = 1 := by
    rw [hw1]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      conj_trivial, h00, h11, h01, h10]
    calc s⁻¹ * (s⁻¹ * (1 - 0) - s⁻¹ * (0 - 1)) = s⁻¹ * s⁻¹ * (1 - 0 - (0 - 1)) := by ring
      _ = 1 := hdiag_minus
  have h01' : ⟪w 0, w 1⟫ = 0 := by
    rw [hw0, hw1]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      conj_trivial, h00, h11, h01, h10]
    ring
  have h02' : ⟪w 0, w 2⟫ = 0 := by
    rw [hw0, hw2]
    simp only [inner_smul_left, inner_add_left, conj_trivial, h02, h12]
    ring
  have h12' : ⟪w 1, w 2⟫ = 0 := by
    rw [hw1, hw2]
    simp only [inner_smul_left, inner_sub_left, conj_trivial, h02, h12]
    ring
  have h10' : ⟪w 1, w 0⟫ = 0 := by rw [real_inner_comm]; exact h01'
  have h20' : ⟪w 2, w 0⟫ = 0 := by rw [real_inner_comm]; exact h02'
  have h21' : ⟪w 2, w 1⟫ = 0 := by rw [real_inner_comm]; exact h12'
  rw [orthonormal_iff_ite]
  intro a b
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rcases a with ⟨_ | _ | _ | _, ha⟩
    · exact h00'
    · exact h11'
    · exact h22
    · omega
  · simp only [hab, ↓reduceIte]
    rcases a with ⟨_ | _ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _ | _, hb⟩
    · exact absurd rfl hab
    · exact h01'
    · exact h02'
    · omega
    · exact h10'
    · exact absurd rfl hab
    · exact h12'
    · omega
    · exact h20'
    · exact h21'
    · exact absurd rfl hab
    · omega
    · omega
    · omega
    · omega
    · omega

end M306Work
open M306Work

theorem verifiedM306 : M306 := by
  intro n hn X hunit hdes h3 ⟨A, ⟨hAsym, hAtr⟩, hAne, hvan, b0, hb0ne, hAb0⟩
  let Am : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of A
  have hAm : Am.IsHermitian := by ext i j; exact hAsym j i
  let Um : Matrix (Fin 3) (Fin 3) ℝ := (hAm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let lam : Fin 3 → ℝ := hAm.eigenvalues
  have hU_star : star Um = Um.transpose := by
    ext i j; simp [Matrix.star_apply, Matrix.transpose_apply]
  have hU_mem := hAm.eigenvectorUnitary.prop
  rw [Matrix.mem_unitaryGroup_iff'] at hU_mem
  have hU_left : Um.transpose * Um = 1 := by simpa [Um, hU_star] using hU_mem
  have hspec : Am = Um * Matrix.diagonal lam * Um.transpose := by
    have h := hAm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hmu : RCLike.ofReal ∘ lam = lam := by funext k; simp
    rw [hmu] at h
    change Am = Um * Matrix.diagonal lam * star Um at h
    rwa [hU_star] at h
  have hU_ortho : ∀ k l : Fin 3, ∑ i : Fin 3, Um i k * Um i l = if k = l then 1 else 0 := by
    intro k l
    have h := congrArg (fun Z : Matrix (Fin 3) (Fin 3) ℝ => Z k l) hU_left
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hA_entry (i j : Fin 3) : A i j = ∑ k : Fin 3, lam k * Um i k * Um j k := by
    have h := congrArg (fun Z : Matrix (Fin 3) (Fin 3) ℝ => Z i j) hspec
    change A i j = ((Um * Matrix.diagonal lam) * Um.transpose) i j at h
    rw [h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply_eq, Matrix.transpose_apply]; ring
    · intro l _ hl; rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
    · simp
  have hlam_sum : lam 0 + lam 1 + lam 2 = 0 := by
    have htr : ∑ i : Fin 3, A i i = ∑ k : Fin 3, lam k := by
      simp_rw [hA_entry]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (∑ i : Fin 3, lam k * Um i k * Um i k) = lam k * ∑ i : Fin 3, Um i k * Um i k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hk, hU_ortho k k]
      simp
    rw [hAtr] at htr
    rw [← Fin.sum_univ_three]
    exact htr.symm
  let u : Fin 3 → E := fun k => WithLp.toLp 2 (fun i : Fin 3 => Um i k)
  have hu_ortho : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [inner_eq_sum_fin3]
    exact hU_ortho k l
  have hqact_u (x : E) (k : Fin 3) : ⟪qact A x, u k⟫ = lam k * ⟪x, u k⟫ := by
    rw [inner_eq_sum_fin3]
    have h1 : ∑ i : Fin 3, (qact A x).ofLp i * (u k).ofLp i =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, lam l * (Um i l * Um i k) * (Um j l * x.ofLp j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ j : Fin 3, A i j * x.ofLp j) * Um i k = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA_entry i j, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, Finset.sum_comm]
    have h2 : (∑ j : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3, lam l * (Um i l * Um i k) * (Um j l * x.ofLp j)) =
        ∑ l : Fin 3, lam l * (∑ i : Fin 3, Um i l * Um i k) * (∑ j : Fin 3, Um j l * x.ofLp j) := by
      rw [Finset.sum_comm]
      have hmid : (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, lam l * (Um i l * Um i k) * (Um j l * x.ofLp j)) =
          ∑ i : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3, lam l * (Um i l * Um i k) * (Um j l * x.ofLp j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hmid, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      have hinner (j : Fin 3) : ∑ i : Fin 3, lam l * (Um i l * Um i k) * (Um j l * x.ofLp j) =
          (lam l * ∑ i : Fin 3, Um i l * Um i k) * (Um j l * x.ofLp j) := by
        calc ∑ i : Fin 3, lam l * (Um i l * Um i k) * (Um j l * x.ofLp j)
            = ∑ i : Fin 3, lam l * (Um i l * Um i k * (Um j l * x.ofLp j)) :=
                Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
          _ = lam l * ∑ i : Fin 3, (Um i l * Um i k) * (Um j l * x.ofLp j) :=
                (Finset.mul_sum _ _ _).symm
          _ = lam l * ((∑ i : Fin 3, Um i l * Um i k) * (Um j l * x.ofLp j)) := by
                rw [← Finset.sum_mul]
          _ = (lam l * ∑ i : Fin 3, Um i l * Um i k) * (Um j l * x.ofLp j) := by
                rw [mul_assoc]
      simp_rw [hinner, ← Finset.mul_sum]
    rw [h2, Finset.sum_eq_single k]
    · have hk_self := hU_ortho k k
      simp only [↓reduceIte] at hk_self
      rw [hk_self, mul_one]
      refine congrArg (lam k * ·) ?_
      rw [inner_eq_sum_fin3]
      refine Finset.sum_congr rfl fun j _ => ?_
      change Um j k * x.ofLp j = x.ofLp j * Um j k
      exact mul_comm _ _
    · intro l _ hlk
      have hlk_self := hU_ortho l k
      simp only [hlk, ↓reduceIte] at hlk_self
      rw [hlk_self, mul_zero, zero_mul]
    · simp
  have hzero : ∃ k0 : Fin 3, lam k0 = 0 := by
    by_contra hall
    push Not at hall
    have hb_coord : ∀ k : Fin 3, ⟪b0, u k⟫ = 0 := by
      intro k
      have hk := hqact_u b0 k
      rw [hAb0, inner_zero_left] at hk
      exact (mul_eq_zero.mp hk.symm).resolve_left (hall k)
    have hbn : ‖b0‖ ^ 2 = 0 := by
      rw [norm_sq_of_orthonormal u hu_ortho b0]
      exact Finset.sum_eq_zero fun k _ => by rw [hb_coord k, sq, zero_mul]
    exact hb0ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hbn))
  have hne : ∃ k1 : Fin 3, lam k1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hAne
    ext i j
    simp [hA_entry i j, hall]
  obtain ⟨k0, p, q, hk0p, hk0q, hpq, hk0, hr_pos, hq_neg⟩ :=
    find_spectral_indices lam hlam_sum hzero hne
  have hqact_form (x : E) : ⟪x, qact A x⟫ = lam p * (⟪x, u p⟫ ^ 2 - ⟪x, u q⟫ ^ 2) := by
    have h1 : ⟪x, qact A x⟫ = ∑ k : Fin 3, lam k * ⟪x, u k⟫ ^ 2 := by
      calc ⟪x, qact A x⟫ = ⟪∑ k : Fin 3, ⟪u k, x⟫ • u k, qact A x⟫ :=
            congrArg (fun y : E => ⟪y, qact A x⟫) (span_repr_orthonormal u hu_ortho x)
        _ = ∑ k : Fin 3, ⟪u k, x⟫ * ⟪u k, qact A x⟫ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [inner_smul_left, conj_trivial]
        _ = ∑ k : Fin 3, lam k * ⟪x, u k⟫ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk_comm : ⟪u k, qact A x⟫ = lam k * ⟪x, u k⟫ := by
              rw [real_inner_comm]
              exact hqact_u x k
            have hk_x : ⟪u k, x⟫ = ⟪x, u k⟫ := by rw [real_inner_comm]
            rw [hk_comm, hk_x]
            ring
    have hfin : (Finset.univ : Finset (Fin 3)) = {k0, p, q} :=
      univ_fin3_eq_triple k0 p q hk0p hk0q hpq
    have hsum3 : (∑ k : Fin 3, lam k * ⟪x, u k⟫ ^ 2) =
        lam k0 * ⟪x, u k0⟫ ^ 2 + lam p * ⟪x, u p⟫ ^ 2 + lam q * ⟪x, u q⟫ ^ 2 := by
      rw [hfin, Finset.sum_insert (by simp [hk0p, hk0q]), Finset.sum_pair hpq, add_assoc]
    rw [h1, hsum3, hk0, hq_neg]
    ring
  let s2 := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let w : Fin 3 → E := ![s2⁻¹ • (u p + u q), s2⁻¹ • (u p - u q), u k0]
  have hw_ortho : Orthonormal ℝ w := by
    have hpp := (orthonormal_iff_ite.mp hu_ortho) p p
    have hqq := (orthonormal_iff_ite.mp hu_ortho) q q
    have hkk := (orthonormal_iff_ite.mp hu_ortho) k0 k0
    have hpq0 := (orthonormal_iff_ite.mp hu_ortho) p q
    have hpk0 := (orthonormal_iff_ite.mp hu_ortho) p k0
    have hqk0 := (orthonormal_iff_ite.mp hu_ortho) q k0
    simp only [↓reduceIte, hpq, hk0p.symm, hk0q.symm] at hpp hqq hkk hpq0 hpk0 hqk0
    exact orthonormal_rot45 (u p) (u q) (u k0) s2 hs2_sq hpp hqq hkk hpq0 hpk0 hqk0
  let Q := mkOrthEquiv w hw_ortho
  have hQ0 (i : Fin n) : Q (X i) 0 = s2⁻¹ * (⟪X i, u p⟫ + ⟪X i, u q⟫) := by
    have hw0 : w 0 = s2⁻¹ • (u p + u q) := rfl
    change ⟪X i, w 0⟫ = _
    rw [hw0]
    simp only [inner_smul_right, inner_add_right]
  have hQ1 (i : Fin n) : Q (X i) 1 = s2⁻¹ * (⟪X i, u p⟫ - ⟪X i, u q⟫) := by
    have hw1 : w 1 = s2⁻¹ • (u p - u q) := rfl
    change ⟪X i, w 1⟫ = _
    rw [hw1]
    simp only [inner_smul_right, inner_sub_right]
  have hprod0 (i : Fin n) : Q (X i) 0 * Q (X i) 1 = 0 := by
    rw [hQ0 i, hQ1 i]
    have hi : ⟪X i, qact A (X i)⟫ = 0 := hvan i
    rw [hqact_form (X i)] at hi
    have hsqdiff : ⟪X i, u p⟫ ^ 2 - ⟪X i, u q⟫ ^ 2 = 0 :=
      (mul_eq_zero.mp hi).resolve_left hr_pos.ne'
    calc s2⁻¹ * (⟪X i, u p⟫ + ⟪X i, u q⟫) * (s2⁻¹ * (⟪X i, u p⟫ - ⟪X i, u q⟫)) =
          s2⁻¹ * s2⁻¹ * (⟪X i, u p⟫ ^ 2 - ⟪X i, u q⟫ ^ 2) := by ring
      _ = 0 := by rw [hsqdiff, mul_zero]
  have hw0_norm : ‖w 0‖ = 1 := by
    have h0 : ‖w 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa using (orthonormal_iff_ite.mp hw_ortho) 0 0
    exact (sq_eq_one_iff.mp h0).resolve_right (by linarith [norm_nonneg (w 0)])
  have hw1_norm : ‖w 1‖ = 1 := by
    have h1 : ‖w 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa using (orthonormal_iff_ite.mp hw_ortho) 1 1
    exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg (w 1)])
  have hm0 := dir_moments X hunit hdes h3 (w 0) hw0_norm
  have hm1 := dir_moments X hunit hdes h3 (w 1) hw1_norm
  let S0 := Finset.univ.filter (fun i : Fin n => Q (X i) 0 ≠ 0)
  let S1 := Finset.univ.filter (fun i : Fin n => Q (X i) 1 ≠ 0)
  have hq0_ge4 : 4 ≤ S0.card :=
    support_card_ge_four hn (fun i => Q (X i) 0) hm0.1 hm0.2.1 hm0.2.2.1 hm0.2.2.2
  have hq1_ge4 : 4 ≤ S1.card :=
    support_card_ge_four hn (fun i => Q (X i) 1) hm1.1 hm1.2.1 hm1.2.2.1 hm1.2.2.2
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    have h0 := (Finset.mem_filter.mp hi0).2
    have h1 := (Finset.mem_filter.mp hi1).2
    exact mul_ne_zero h0 h1 (hprod0 i)
  have hcard_sum : S0.card + S1.card ≤ n := by
    calc S0.card + S1.card = (S0 ∪ S1).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hn8 : n = 8 := by omega
  have hS0_4 : S0.card = 4 := by omega
  have hS1_4 : S1.card = 4 := by omega
  refine ⟨hn8, Q, hprod0, ?_⟩
  intro a ha
  have ha01 : a = 0 ∨ a = 1 := by
    revert a ha
    decide
  rcases ha01 with rfl | rfl
  · have heq : {i : Fin n | Q (X i) 0 ≠ 0} = (S0 : Set (Fin n)) := by
      ext i; simp [S0]
    rw [heq, Set.ncard_coe_finset, hS0_4]
  · have heq : {i : Fin n | Q (X i) 1 ≠ 0} = (S1 : Set (Fin n)) := by
      ext i; simp [S1]
    rw [heq, Set.ncard_coe_finset, hS1_4]

end Sphere.Proofs
