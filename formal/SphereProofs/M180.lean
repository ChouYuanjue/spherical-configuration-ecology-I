import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M180Work

private lemma angleAt_comm {n : ℕ} (X : Points n) (t : ℝ) (a b : Fin n) :
    angleAt X t a b = angleAt X t b a := by
  simp only [angleAt, real_inner_comm]

private lemma angleAt_contact {n : ℕ} {X : Points n} {t : ℝ} {a b : Fin n}
    (hc : contact X t a b) (ht0 : 0 < t) (ht1 : t < 1) :
    angleAt X t a b = alpha t := by
  dsimp only [angleAt, alpha]
  rw [hc.2]
  have hs2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 + t ≠ 0 := by linarith
  have hratio : (t - t ^ 2) / (1 - t ^ 2) = t / (1 + t) := by
    field_simp [hs2, h2]
    ring
  rw [hratio]

private lemma angleAt_cos_eq {n : ℕ} {X : Points n} {t : ℝ} {v a b : Fin n}
    (hv : ‖X v‖ = 1) (ha : ‖X a‖ = 1) (hb : ‖X b‖ = 1)
    (hva : ⟪X v, X a⟫ = t) (hvb : ⟪X v, X b⟫ = t)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ⟪X a, X b⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos (angleAt X t a b) := by
  let u : E := X a - t • X v
  let w : E := X b - t • X v
  have hvv : ⟪X v, X v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have haa : ⟪X a, X a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪X b, X b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hav : ⟪X a, X v⟫ = t := by rw [real_inner_comm]; exact hva
  have hbv : ⟪X b, X v⟫ = t := by rw [real_inner_comm]; exact hvb
  have hu2 : ‖u‖ ^ 2 = 1 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [u]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      haa, hva, hav, hvv]
    ring
  have hw2 : ‖w‖ ^ 2 = 1 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hbb, hvb, hbv, hvv]
    ring
  have huw : ⟪u, w⟫ = ⟪X a, X b⟫ - t ^ 2 := by
    dsimp only [u, w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hav, hvb, hvv]
    ring
  have hs2 : 0 < 1 - t ^ 2 := by nlinarith
  have hnorm_prod : ‖u‖ * ‖w‖ = 1 - t ^ 2 := by
    have hnu : 0 ≤ ‖u‖ := norm_nonneg u
    have hnw : 0 ≤ ‖w‖ := norm_nonneg w
    have h1 : ‖u‖ = Real.sqrt (1 - t ^ 2) := by rw [← Real.sqrt_sq hnu, hu2]
    have h2 : ‖w‖ = Real.sqrt (1 - t ^ 2) := by rw [← Real.sqrt_sq hnw, hw2]
    rw [h1, h2, ← sq, Real.sq_sqrt hs2.le]
  have habs : |⟪X a, X b⟫ - t ^ 2| ≤ 1 - t ^ 2 := by
    rw [← huw, ← hnorm_prod]
    exact abs_real_inner_le_norm u w
  have hbound : -1 ≤ (⟪X a, X b⟫ - t ^ 2) / (1 - t ^ 2) ∧ (⟪X a, X b⟫ - t ^ 2) / (1 - t ^ 2) ≤ 1 := by
    rw [abs_le] at habs
    exact ⟨(le_div_iff₀ hs2).mpr (by linarith [habs.1]), (div_le_iff₀ hs2).mpr (by linarith [habs.2])⟩
  have hcos : Real.cos (angleAt X t a b) = (⟪X a, X b⟫ - t ^ 2) / (1 - t ^ 2) := by
    dsimp only [angleAt]
    exact Real.cos_arccos hbound.1 hbound.2
  rw [hcos]
  field_simp [hs2.ne']
  ring

private lemma fan_deg3_sum_aux {n : ℕ} {X : Points n} {t : ℝ} {v a b c : Fin n}
    (u : Fin 3 → Fin n) (hu_inj : Function.Injective u)
    (hu_mem : ∀ i, contact X t v i ↔ ∃ k, u k = i)
    (hsum : ∑ k : Fin 3, angleAt X t (u k) (u (k + 1)) = 2 * Real.pi)
    (hN : ∀ z, contact X t v z ↔ z = a ∨ z = b ∨ z = c) :
    angleAt X t a b + angleAt X t b c + angleAt X t c a = 2 * Real.pi := by
  have hu0 : u 0 = a ∨ u 0 = b ∨ u 0 = c := (hN (u 0)).mp ((hu_mem (u 0)).mpr ⟨0, rfl⟩)
  have hu1 : u 1 = a ∨ u 1 = b ∨ u 1 = c := (hN (u 1)).mp ((hu_mem (u 1)).mpr ⟨1, rfl⟩)
  have hu2 : u 2 = a ∨ u 2 = b ∨ u 2 = c := (hN (u 2)).mp ((hu_mem (u 2)).mpr ⟨2, rfl⟩)
  have h01 : u 0 ≠ u 1 := hu_inj.ne (by decide)
  have h02 : u 0 ≠ u 2 := hu_inj.ne (by decide)
  have h12 : u 1 ≠ u 2 := hu_inj.ne (by decide)
  rw [Fin.sum_univ_three] at hsum
  change angleAt X t (u 0) (u 1) + angleAt X t (u 1) (u 2) + angleAt X t (u 2) (u 0) =
    2 * Real.pi at hsum
  rcases hu0 with h0 | h0 | h0 <;> rcases hu1 with h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2 <;>
    simp only [h0, h1, h2] at h01 h02 h12 hsum
  all_goals first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | exact hsum
    | (rw [← hsum, angleAt_comm X t a c, angleAt_comm X t c b, angleAt_comm X t b a]; ring)
    | (rw [← hsum]; ring)

private lemma fan_deg3_sum {n : ℕ} {X : Points n} {t : ℝ} {v a b c : Fin n}
    (hFan : Fan X t v)
    (hN : ∀ z, contact X t v z ↔ z = a ∨ z = b ∨ z = c) :
    angleAt X t a b + angleAt X t b c + angleAt X t c a = 2 * Real.pi := by
  rcases hFan with ⟨d, _hd, u, hd34, hu_inj, hu_mem, _, hsum, _⟩
  rcases hd34 with rfl | rfl
  · exact fan_deg3_sum_aux u hu_inj hu_mem hsum hN
  · exfalso
    have hin : ∀ k : Fin 4, u k ∈ ({a, b, c} : Finset (Fin n)) := fun k => by
      have hk := (hN (u k)).mp ((hu_mem (u k)).mpr ⟨k, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hk
    have hsub : Finset.univ.image u ⊆ ({a, b, c} : Finset (Fin n)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      exact hin k
    have hcard_img : (Finset.univ.image u).card = 4 := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_set : ({a, b, c} : Finset (Fin n)).card ≤ 3 := by
      linarith [Finset.card_insert_le a {b, c}, Finset.card_insert_le b {c},
        Finset.card_singleton c]
    have hle := Finset.card_le_card hsub
    omega

private lemma maxLe_of_maxEq {n : ℕ} {X : Points n} {t : ℝ} (hM : MaxEq X t) :
    ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫ ≤ t := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hM.1 i j hlt
  · rw [real_inner_comm]
    exact hM.1 j i hlt

end M180Work
open M180Work

theorem verifiedM180 (hM170 : M170) (hM171 : M171) (hM178 : M178) (hM179 : M179) : M180 := by
  intro n X t hSt hLim hLoc hReal
  have ht0 : 0 < t := hSt.pos
  have htq : t ≤ codeQ := hSt.upper
  have hF : AngleFacts t := hM170 t ht0 htq
  have ht1 : t < 1 := lt_trans hF.small (by norm_num)
  have hMax : ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫ ≤ t := maxLe_of_maxEq hSt.attained
  rcases hReal with ⟨hlen6, p, hp⟩
  change 6 ≤ n at hlen6
  let q : Fin 6 → Fin n := fun k => p ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlen6⟩
  have hq_ne : ∀ {i j : Fin 6}, i ≠ j → q i ≠ q j := by
    intro i j hij h
    apply hij
    exact Fin.ext (by have := congrArg Fin.val (p.injective h); simpa [q] using this)
  have hcon : ∀ i j : Fin 6,
      j.val ∈ ((rows .g6A)[i.val]?.getD []) → contact X t (q i) (q j) := by
    intro i j hmem
    exact (hp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen6⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen6⟩).mpr hmem
  have hncon : ∀ i j : Fin 6,
      j.val ∉ ((rows .g6A)[i.val]?.getD []) → ¬ contact X t (q i) (q j) := by
    intro i j hnmem hc
    exact hnmem ((hp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen6⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen6⟩).mp hc)
  have hN_of : ∀ i a b c : Fin 6,
      ((rows .g6A)[i.val]?.getD []) = [a.val, b.val, c.val] →
      ∀ z : Fin n, contact X t (q i) z ↔ z = q a ∨ z = q b ∨ z = q c := by
    intro i a b c hrow z
    have hz := hp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen6⟩ (p.symm z)
    rw [Equiv.apply_symm_apply, hrow] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    constructor
    · intro hcz
      rcases hz.mp hcz with h | h | h
      · left; exact (Equiv.apply_symm_apply p z).symm.trans (congrArg p (Fin.ext h))
      · right; left; exact (Equiv.apply_symm_apply p z).symm.trans (congrArg p (Fin.ext h))
      · right; right; exact (Equiv.apply_symm_apply p z).symm.trans (congrArg p (Fin.ext h))
    · intro hzq
      apply hz.mpr
      rcases hzq with rfl | rfl | rfl
      · left; simp [q]
      · right; left; simp [q]
      · right; right; simp [q]
  have e01 : contact X t (q 0) (q 1) := hcon 0 1 (by decide)
  have e02 : contact X t (q 0) (q 2) := hcon 0 2 (by decide)
  have e03 : contact X t (q 0) (q 3) := hcon 0 3 (by decide)
  have e10 : contact X t (q 1) (q 0) := hcon 1 0 (by decide)
  have e12 : contact X t (q 1) (q 2) := hcon 1 2 (by decide)
  have e14 : contact X t (q 1) (q 4) := hcon 1 4 (by decide)
  have e20 : contact X t (q 2) (q 0) := hcon 2 0 (by decide)
  have e21 : contact X t (q 2) (q 1) := hcon 2 1 (by decide)
  have e25 : contact X t (q 2) (q 5) := hcon 2 5 (by decide)
  have e30 : contact X t (q 3) (q 0) := hcon 3 0 (by decide)
  have e34 : contact X t (q 3) (q 4) := hcon 3 4 (by decide)
  have e35 : contact X t (q 3) (q 5) := hcon 3 5 (by decide)
  have e41 : contact X t (q 4) (q 1) := hcon 4 1 (by decide)
  have e43 : contact X t (q 4) (q 3) := hcon 4 3 (by decide)
  have e45 : contact X t (q 4) (q 5) := hcon 4 5 (by decide)
  have e52 : contact X t (q 5) (q 2) := hcon 5 2 (by decide)
  have e53 : contact X t (q 5) (q 3) := hcon 5 3 (by decide)
  have e54 : contact X t (q 5) (q 4) := hcon 5 4 (by decide)
  have hf0 := fan_deg3_sum (hLoc.fans (q 0) ⟨q 1, e01⟩) (hN_of 0 1 2 3 rfl)
  have hf1 := fan_deg3_sum (hLoc.fans (q 1) ⟨q 0, e10⟩) (hN_of 1 0 2 4 rfl)
  have hf2 := fan_deg3_sum (hLoc.fans (q 2) ⟨q 0, e20⟩) (hN_of 2 0 1 5 rfl)
  have hf3 := fan_deg3_sum (hLoc.fans (q 3) ⟨q 0, e30⟩) (hN_of 3 0 4 5 rfl)
  have hf4 := fan_deg3_sum (hLoc.fans (q 4) ⟨q 1, e41⟩) (hN_of 4 1 3 5 rfl)
  have hf5 := fan_deg3_sum (hLoc.fans (q 5) ⟨q 2, e52⟩) (hN_of 5 2 3 4 rfl)
  rw [angleAt_contact e12 ht0 ht1] at hf0
  rw [angleAt_contact e02 ht0 ht1] at hf1
  rw [angleAt_contact e01 ht0 ht1] at hf2
  rw [angleAt_contact e45 ht0 ht1] at hf3
  rw [angleAt_contact e35 ht0 ht1] at hf4
  rw [angleAt_contact e34 ht0 ht1] at hf5
  set A0 := angleAt X t (q 0) (q 4)
  set A1 := angleAt X t (q 1) (q 3)
  set B0 := angleAt X t (q 0) (q 5)
  set B1 := angleAt X t (q 2) (q 3)
  set C0 := angleAt X t (q 1) (q 5)
  set C1 := angleAt X t (q 2) (q 4)
  rw [angleAt_comm X t (q 3) (q 1)] at hf0
  rw [angleAt_comm X t (q 4) (q 0)] at hf1
  rw [angleAt_comm X t (q 5) (q 0)] at hf2
  rw [angleAt_comm X t (q 5) (q 0)] at hf3
  rw [angleAt_comm X t (q 5) (q 1)] at hf4
  rw [angleAt_comm X t (q 4) (q 2)] at hf5
  have hB1 : B1 = A0 := by linarith
  have hC0 : C0 = A0 := by linarith
  have hB0 : B0 = A1 := by linarith
  have hC1 : C1 = A1 := by linarith
  have hsq : SquareContact X t (q 0) (q 1) (q 4) (q 3) :=
    ⟨hq_ne (by decide), hq_ne (by decide), e01, e14, e43, e30,
      hncon 0 4 (by decide), hncon 1 3 (by decide)⟩
  have hSqA := hLoc.squares (q 0) (q 1) (q 4) (q 3) hsq
  have hA0_range : A0 ∈ Set.Ioo (alpha t) (2 * alpha t) := ⟨hSqA.1, hSqA.2.1⟩
  have hA1_adj : A1 = adjacentAngle t A0 := hSqA.2.2
  have hA0_Ioo : A0 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos, hF.range.1, hA0_range.1],
      by linarith [Real.pi_pos, hF.range.2, hA0_range.2]⟩
  rcases hLim with ⟨hn7, hm, htm⟩ | ⟨_hn8, ht57⟩
  · have ht4 : t < 1 / 4 := by
      have : codeM < 1 / 4 := by linarith [hm.2.1]
      linarith
    let A : Points 3 := fun i => match i.val with | 0 => X (q 0) | 1 => X (q 1) | _ => X (q 2)
    let B : Points 3 := fun i => match i.val with | 0 => X (q 3) | 1 => X (q 4) | _ => X (q 5)
    have hUA : UnitPoints A := fun i => by fin_cases i <;> exact hSt.config.2 _
    have hUB : UnitPoints B := fun i => by fin_cases i <;> exact hSt.config.2 _
    have hAA : ∀ i j : Fin 3, i ≠ j → ⟪A i, A j⟫ = t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [A]
      all_goals first
        | exact absurd rfl hij
        | exact e01.2 | exact e02.2
        | exact e10.2 | exact e12.2
        | exact e20.2 | exact e21.2
    have hBB : ∀ i j : Fin 3, i ≠ j → ⟪B i, B j⟫ = t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [B]
      all_goals first
        | exact absurd rfl hij
        | exact e34.2 | exact e35.2
        | exact e43.2 | exact e45.2
        | exact e53.2 | exact e54.2
    have hAB_le : ∀ i j : Fin 3, ⟪A i, B j⟫ ≤ t := by
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp [A, B] <;> exact hMax _ _ (hq_ne (by decide))
    have hc04 : ⟪X (q 0), X (q 4)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A0 :=
      angleAt_cos_eq (hSt.config.2 (q 1)) (hSt.config.2 (q 0)) (hSt.config.2 (q 4))
        e10.2 e14.2 ht0 ht1
    have hc15 : ⟪X (q 1), X (q 5)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A0 := by
      rw [← hC0]
      exact angleAt_cos_eq (hSt.config.2 (q 2)) (hSt.config.2 (q 1)) (hSt.config.2 (q 5))
        e21.2 e25.2 ht0 ht1
    have hc23 : ⟪X (q 2), X (q 3)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A0 := by
      rw [← hB1]
      exact angleAt_cos_eq (hSt.config.2 (q 0)) (hSt.config.2 (q 2)) (hSt.config.2 (q 3))
        e02.2 e03.2 ht0 ht1
    have hc05 : ⟪X (q 0), X (q 5)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A1 := by
      rw [← hB0]
      exact angleAt_cos_eq (hSt.config.2 (q 2)) (hSt.config.2 (q 0)) (hSt.config.2 (q 5))
        e20.2 e25.2 ht0 ht1
    have hc13 : ⟪X (q 1), X (q 3)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A1 :=
      angleAt_cos_eq (hSt.config.2 (q 0)) (hSt.config.2 (q 1)) (hSt.config.2 (q 3))
        e01.2 e03.2 ht0 ht1
    have hc24 : ⟪X (q 2), X (q 4)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A1 := by
      rw [← hC1]
      exact angleAt_cos_eq (hSt.config.2 (q 1)) (hSt.config.2 (q 2)) (hSt.config.2 (q 4))
        e12.2 e14.2 ht0 ht1
    have hsum_eq : ∀ i j : Fin 3, ⟪B i, ∑ k, A k⟫ = ⟪B j, ∑ k, A k⟫ := by
      have hA0 : A 0 = X (q 0) := rfl
      have hA1 : A 1 = X (q 1) := rfl
      have hA2 : A 2 = X (q 2) := rfl
      have hB0v : B 0 = X (q 3) := rfl
      have hB1v : B 1 = X (q 4) := rfl
      have hB2v : B 2 = X (q 5) := rfl
      have hs0 : ⟪B 0, ∑ k, A k⟫ = t + (t ^ 2 + (1 - t ^ 2) * Real.cos A0) +
          (t ^ 2 + (1 - t ^ 2) * Real.cos A1) := by
        have r31 : ⟪X (q 3), X (q 1)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A1 := by
          rw [real_inner_comm]; exact hc13
        have r32 : ⟪X (q 3), X (q 2)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A0 := by
          rw [real_inner_comm]; exact hc23
        rw [inner_sum, Fin.sum_univ_three, hA0, hA1, hA2, hB0v, e30.2, r31, r32]
        ring
      have hs1 : ⟪B 1, ∑ k, A k⟫ = t + (t ^ 2 + (1 - t ^ 2) * Real.cos A0) +
          (t ^ 2 + (1 - t ^ 2) * Real.cos A1) := by
        have r40 : ⟪X (q 4), X (q 0)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A0 := by
          rw [real_inner_comm]; exact hc04
        have r42 : ⟪X (q 4), X (q 2)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A1 := by
          rw [real_inner_comm]; exact hc24
        rw [inner_sum, Fin.sum_univ_three, hA0, hA1, hA2, hB1v, r40, e41.2, r42]
        ring
      have hs2 : ⟪B 2, ∑ k, A k⟫ = t + (t ^ 2 + (1 - t ^ 2) * Real.cos A0) +
          (t ^ 2 + (1 - t ^ 2) * Real.cos A1) := by
        have r50 : ⟪X (q 5), X (q 0)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A1 := by
          rw [real_inner_comm]; exact hc05
        have r51 : ⟪X (q 5), X (q 1)⟫ = t ^ 2 + (1 - t ^ 2) * Real.cos A0 := by
          rw [real_inner_comm]; exact hc15
        rw [inner_sum, Fin.sum_univ_three, hA0, hA1, hA2, hB2v, r50, r51, e52.2]
        ring
      have hsB : ∀ i : Fin 3,
          ⟪B i, ∑ k, A k⟫ = t + (t ^ 2 + (1 - t ^ 2) * Real.cos A0) +
            (t ^ 2 + (1 - t ^ 2) * Real.cos A1) := by
        intro i
        fin_cases i
        · exact hs0
        · exact hs1
        · exact hs2
      intro i j
      rw [hsB i, hsB j]
    let u6 : Fin n := p ⟨6, by omega⟩
    have hne6 : ∀ k : Fin 6, u6 ≠ q k := by
      intro k h
      have hfin : 6 = k.val := congrArg Fin.val (p.injective h)
      omega
    have hu_norm : ‖X u6‖ = 1 := hSt.config.2 u6
    have huA : ∀ i, ⟪X u6, A i⟫ ≤ t := by
      intro i
      fin_cases i <;> dsimp only [A] <;> exact hMax _ _ (hne6 _)
    have huB : ∀ i, ⟪X u6, B i⟫ ≤ t := by
      intro i
      fin_cases i <;> dsimp only [B] <;> exact hMax _ _ (hne6 _)
    exact hM179 A B t ht0 ht4 hUA hUB hAA hBB hAB_le hsum_eq (X u6) hu_norm huA huB
  · have hsum_le := (hM171 t ht0 htq).2 A0 hA0_Ioo
    have hC := hM178 t ht0 htq
    have hrho_lt := hC.upper ht57
    change alpha t + B1 + A1 = 2 * Real.pi at hf0
    rw [hA1_adj] at hf0
    have hlow : 3 * Real.pi / 2 < A0 + adjacentAngle t A0 := by
      linarith [hF.range.2, hB1, hf0]
    linarith

end Sphere.Proofs
