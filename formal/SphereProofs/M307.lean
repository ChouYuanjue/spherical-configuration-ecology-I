import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M307Work

private def signs4Z (j : Fin 4) (a : Fin 3) : ℤ :=
  (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] : Fin 4 → Fin 3 → ℤ) j a

private lemma signs4_eq_cast (j : Fin 4) (a : Fin 3) : signs4 j a = (signs4Z j a : ℝ) := by
  fin_cases j <;> fin_cases a <;> norm_num [signs4, signs4Z]

private lemma signs4_perm_search :
    ∀ a0 a1 a2 a3 : Fin 4,
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      ∃ p0 p1 p2 : Fin 3, p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧
        ∀ i : Fin 4, ∀ a : Fin 3,
          signs4Z ((![a0, a1, a2, a3] : Fin 4 → Fin 4) i) a =
            signs4Z a0 a * signs4Z i ((![p0, p1, p2] : Fin 3 → Fin 3) a) := by
  decide

private lemma expansion_eq (Y : Points 4) (i : Fin 4) :
    Y i = center4 Y + ∑ a : Fin 3, signs4 i a • axis4 Y a := by
  unfold center4 axis4
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, signs4, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  fin_cases i <;> ext d <;> simp <;> ring

private lemma pair_sum_eq (Y : Points 4) (i j : Fin 4) (a : Fin 3)
    (hij : i ≠ j) (hs : signs4 i a = signs4 j a) :
    Y i + Y j = (2 : ℝ) • (center4 Y + signs4 i a • axis4 Y a) := by
  unfold center4 axis4
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    (try exact absurd rfl hij) <;>
    dsimp [signs4] at hs ⊢ <;>
    (try (exfalso; norm_num at hs; done)) <;>
    (ext d; simp [Fin.sum_univ_four]; ring)

end M307Work
open M307Work

theorem verifiedM307 : M307 := by
  intro Y r hY
  let c := center4 Y
  let u := axis4 Y
  have hnormsq (k : Fin 4) : ⟪Y k, Y k⟫ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hY k]
  refine ⟨fun i => expansion_eq Y i, ?_, ?_, ?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq (center4 Y)]
    simp_rw [← real_inner_self_eq_norm_sq (axis4 Y _)]
    dsimp [center4, axis4, signs4]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, conj_trivial,
      hnormsq 0, hnormsq 1, hnormsq 2, hnormsq 3,
      real_inner_comm (Y 1) (Y 0), real_inner_comm (Y 2) (Y 0), real_inner_comm (Y 3) (Y 0),
      real_inner_comm (Y 2) (Y 1), real_inner_comm (Y 3) (Y 1), real_inner_comm (Y 3) (Y 2)]
    ring
  · intro i j k hij hjk hki
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (try (exfalso; first | exact hij (by decide) | exact hjk (by decide) | exact hki (by decide))) <;>
      (dsimp [center4, axis4, signs4]
       simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
         inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
         one_smul, neg_smul, inner_neg_left, inner_neg_right,
         hnormsq 0, hnormsq 1, hnormsq 2, hnormsq 3,
         real_inner_comm (Y 1) (Y 0), real_inner_comm (Y 2) (Y 0), real_inner_comm (Y 3) (Y 0),
         real_inner_comm (Y 2) (Y 1), real_inner_comm (Y 3) (Y 1), real_inner_comm (Y 3) (Y 2)]
       ring)
  · intro i j a hij hs
    have hpair := pair_sum_eq Y i j a hij hs
    have hlhs : ⟪Y i + Y j, Y i + Y j⟫ = 2 * r ^ 2 + 2 * dGram Y i j := by
      rw [inner_add_left, inner_add_right, inner_add_right, hnormsq i, hnormsq j,
        real_inner_comm (Y i) (Y j)]
      have hd : dGram Y i j = ⟪Y i, Y j⟫ := rfl
      rw [hd]
      ring
    have hrhs : ⟪(2 : ℝ) • (c + signs4 i a • u a), (2 : ℝ) • (c + signs4 i a • u a)⟫ =
        4 * ‖c + signs4 i a • u a‖ ^ 2 := by
      rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
      ring
    rw [hpair] at hlhs
    linarith [hlhs, hrhs]
  · intro σ
    have hinj := σ.injective
    obtain ⟨p0, p1, p2, hp01, hp02, hp12, hspec⟩ :=
      signs4_perm_search (σ 0) (σ 1) (σ 2) (σ 3)
        (fun h => by have := hinj h; simp at this)
        (fun h => by have := hinj h; simp at this)
        (fun h => by have := hinj h; simp at this)
        (fun h => by have := hinj h; simp at this)
        (fun h => by have := hinj h; simp at this)
        (fun h => by have := hinj h; simp at this)
    let f : Fin 3 → Fin 3 := ![p0, p1, p2]
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f]
    have hf_sur : Function.Surjective f := by
      intro y
      fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;> fin_cases y <;>
        simp_all [f] <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
    let π : Equiv.Perm (Fin 3) := Equiv.ofBijective f ⟨hf_inj, hf_sur⟩
    refine ⟨π, σ 0, fun i a => ?_⟩
    rw [signs4_eq_cast, signs4_eq_cast, signs4_eq_cast]
    have hmat : σ i = (![σ 0, σ 1, σ 2, σ 3] : Fin 4 → Fin 4) i := by
      fin_cases i <;> rfl
    have hZ := hspec i a
    rw [← hmat] at hZ
    change ((signs4Z (σ i) a : ℝ)) = (signs4Z (σ 0) a : ℝ) * (signs4Z i (f a) : ℝ)
    exact_mod_cast hZ

end Sphere.Proofs
