import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamLocal

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M156Work

private lemma contact_symm {n : ℕ} {X : Points n} {t : ℝ} {a b : Fin n}
    (h : contact X t a b) : contact X t b a :=
  ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩

private lemma ncard_equiv_congr {α β : Type*} [Finite α] [Finite β]
    {s : Set α} {t : Set β} (e : α ≃ β) (h : ∀ a, a ∈ s ↔ e a ∈ t) :
    s.ncard = t.ncard :=
  Set.ncard_congr (fun a _ => e a)
    (fun a ha => (h a).mp ha)
    (fun _ _ _ _ heq => e.injective heq)
    (fun b hb => ⟨e.symm b, (h (e.symm b)).mpr (by simpa using hb), e.apply_symm_apply b⟩)

private lemma ncard_le_finset_card {α : Type*} [Finite α]
    (s : Set α) (F : Finset α) (hsub : ∀ a ∈ s, a ∈ F) :
    s.ncard ≤ F.card := by
  classical
  rw [← Set.ncard_coe_finset F]
  exact Set.ncard_le_ncard hsub

private lemma valency_eq_of_fan {n d : ℕ} {X : Points n} {t : ℝ} {v : Fin n}
    (u : Fin d → Fin n) (hu_inj : Function.Injective u)
    (hu_mem : ∀ i, contact X t v i ↔ ∃ k, u k = i) :
    valency (contact X t) v = d := by
  classical
  have himg : {j : Fin n | contact X t v j} = (Finset.univ.image u : Set (Fin n)) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    exact hu_mem j
  change {j : Fin n | contact X t v j}.ncard = d
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hu_inj,
    Finset.card_univ, Fintype.card_fin]

private lemma marked_adj_in_fan {n : ℕ} {X : Points n} {t : ℝ} (hSt : Stable X t)
    (hM155 : M155) {d : ℕ} [NeZero d] {v i j : Fin n} {u : Fin d → Fin n}
    (_hu_inj : Function.Injective u)
    (hu_next : ∀ x y, NextRay X t x v y ↔ ∃ k : Fin d, u k = x ∧ u (k + 1) = y)
    (hm : marked (contact X t) v i j) :
    ∃ k : Fin d, (u k = i ∧ u (k + 1) = j) ∨ (u k = j ∧ u (k + 1) = i) := by
  rcases hm with ⟨hij, hvi, hvj, hcon | ⟨z, hzv, hnvz, hiz, hjz⟩⟩
  · have hnext := hM155 X t hSt i v j hij hvi hvj (Or.inl hcon)
    rcases hnext with h | h
    · obtain ⟨k, hk1, hk2⟩ := (hu_next i j).mp h
      exact ⟨k, Or.inl ⟨hk1, hk2⟩⟩
    · obtain ⟨k, hk1, hk2⟩ := (hu_next j i).mp h
      exact ⟨k, Or.inr ⟨hk1, hk2⟩⟩
  · have hdiag : contact X t i j ∨ ∃ w, SquareContact X t i v j w := by
      by_cases hcon : contact X t i j
      · exact Or.inl hcon
      · exact Or.inr ⟨z, hij, hzv.symm, contact_symm hvi, hvj, hjz, contact_symm hiz, hcon, hnvz⟩
    have hnext := hM155 X t hSt i v j hij hvi hvj hdiag
    rcases hnext with h | h
    · obtain ⟨k, hk1, hk2⟩ := (hu_next i j).mp h
      exact ⟨k, Or.inl ⟨hk1, hk2⟩⟩
    · obtain ⟨k, hk1, hk2⟩ := (hu_next j i).mp h
      exact ⟨k, Or.inr ⟨hk1, hk2⟩⟩

private lemma no_triangle_fin4 :
    ∀ a b c : Fin 4,
      (b = a + 1 ∨ a = b + 1) → (c = b + 1 ∨ b = c + 1) → (a = c + 1 ∨ c = a + 1) → False := by
  decide

private lemma exists_noncontact_fin3 {n : ℕ} {X : Points n} {t : ℝ}
    (hF : AngleFacts t) {u : Fin 3 → Fin n}
    (hsum : ∑ k : Fin 3, angleAt X t (u k) (u (k + 1)) = 2 * Real.pi)
    (hbounds : ∀ k : Fin 3,
      alpha t ≤ angleAt X t (u k) (u (k + 1)) ∧
      angleAt X t (u k) (u (k + 1)) < Real.pi ∧
      (angleAt X t (u k) (u (k + 1)) = alpha t ↔ contact X t (u k) (u (k + 1)))) :
    ∃ k₀ : Fin 3, ∀ k : Fin 3, contact X t (u k) (u (k + 1)) → k = k₀ := by
  classical
  let A : Finset (Fin 3) := Finset.univ.filter fun k => contact X t (u k) (u (k + 1))
  by_cases hcard : A.card ≤ 1
  · by_cases hem : A.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hem
      refine ⟨k₀, fun k hk => ?_⟩
      have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      exact Finset.card_le_one.mp hcard k hkA k₀ hk₀
    · rw [Finset.not_nonempty_iff_eq_empty] at hem
      refine ⟨0, fun k hk => ?_⟩
      have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [hem] at hkA
      exact absurd hkA (Finset.notMem_empty k)
  · exfalso
    obtain ⟨k₁, hk₁, k₂, hk₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have ha1 : angleAt X t (u k₁) (u (k₁ + 1)) = alpha t :=
      (hbounds k₁).2.2.mpr (Finset.mem_filter.mp hk₁).2
    have ha2 : angleAt X t (u k₂) (u (k₂ + 1)) = alpha t :=
      (hbounds k₂).2.2.mpr (Finset.mem_filter.mp hk₂).2
    have h3cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k => by fin_cases k <;> simp
    rw [Fin.sum_univ_three] at hsum
    have hb0 := (hbounds 0).2.1
    have hb1 := (hbounds 1).2.1
    have hb2 := (hbounds 2).2.1
    rcases h3cases k₁ with rfl | rfl | rfl <;> rcases h3cases k₂ with rfl | rfl | rfl <;>
      first | exact absurd rfl h12 | linarith [hF.range.2]

private lemma exists_noncontact_fin4 {n : ℕ} {X : Points n} {t : ℝ}
    (hF : AngleFacts t) {u : Fin 4 → Fin n}
    (hsum : ∑ k : Fin 4, angleAt X t (u k) (u (k + 1)) = 2 * Real.pi)
    (hbounds : ∀ k : Fin 4,
      alpha t ≤ angleAt X t (u k) (u (k + 1)) ∧
      angleAt X t (u k) (u (k + 1)) < Real.pi ∧
      (angleAt X t (u k) (u (k + 1)) = alpha t ↔ contact X t (u k) (u (k + 1)))) :
    ∃ k₀ : Fin 4, ¬ contact X t (u k₀) (u (k₀ + 1)) := by
  by_contra hall
  push Not at hall
  have h4 : ∑ k : Fin 4, angleAt X t (u k) (u (k + 1)) = 4 * alpha t := by
    calc
      ∑ k : Fin 4, angleAt X t (u k) (u (k + 1)) = ∑ _k : Fin 4, alpha t :=
        Finset.sum_congr rfl fun k _ => (hbounds k).2.2.mpr (hall k)
      _ = 4 * alpha t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  linarith [hF.range.2]

end M156Work
open M156Work

theorem verifiedM156 (hM153 : M153) (hM154 : M154) (hM155 : M155) (hM170 : M170) : M156 := by
  intro n X t hSt
  have ht0 : 0 < t := hSt.pos
  have htq : t ≤ codeQ := hSt.upper
  have hF : AngleFacts t := hM170 t ht0 htq
  have ht1 : t < 1 := lt_trans hF.small (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h; exact h.1 rfl
  · intro i j h; exact contact_symm h
  · obtain ⟨i, j, hij, heq⟩ := hSt.attained.2
    exact ⟨i, j, hij.ne, heq.symm⟩
  · intro i
    by_cases hi : ∃ a, contact X t i a
    · obtain ⟨d, _hd, u, hd34, hu_inj, hu_mem, _, _, _⟩ := hM154 X t hSt i hi
      have hval := valency_eq_of_fan u hu_inj hu_mem
      rcases hd34 with rfl | rfl
      · right; left; exact hval
      · right; right; exact hval
    · left
      have hem : {j : Fin n | contact X t i j} = ∅ := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hc; exact hi ⟨j, hc⟩
      change {j : Fin n | contact X t i j}.ncard = 0
      rw [hem, Set.ncard_empty]
  · intro i j hij
    exact (hM153 X t hSt.config ht0 ht1 i j hij).1
  · intro v
    classical
    by_cases hv : ∃ a, contact X t v a
    · obtain ⟨d, _hd, u, hd34, hu_inj, hu_mem, hu_next, hsum, hbounds⟩ :=
        hM154 X t hSt v hv
      have hval := valency_eq_of_fan u hu_inj hu_mem
      rcases hd34 with rfl | rfl
      · rw [hval, show (if (3 : ℕ) = 3 then 2 else 6) = 2 from rfl]
        obtain ⟨k₀, hk₀⟩ := exists_noncontact_fin3 hF hsum hbounds
        let F : Finset (Fin n × Fin n) := {(u k₀, u (k₀ + 1)), (u (k₀ + 1), u k₀)}
        have hsub : ∀ e ∈ {e : Fin n × Fin n | contact X t v e.1 ∧ contact X t v e.2 ∧
            contact X t e.1 e.2}, e ∈ F := by
          rintro ⟨x, y⟩ ⟨hvx, hvy, hxy⟩
          have hm : marked (contact X t) v x y := ⟨hxy.1, hvx, hvy, Or.inl hxy⟩
          obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := marked_adj_in_fan hSt hM155 hu_inj hu_next hm
          · have hk := hk₀ k hxy
            subst hk
            exact Finset.mem_insert_self _ _
          · have hk := hk₀ k (contact_symm hxy)
            subst hk
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hle := ncard_le_finset_card _ F hsub
        have hcard : F.card ≤ 2 := Finset.card_le_two
        exact hle.trans hcard
      · rw [hval, show (if (4 : ℕ) = 3 then 2 else 6) = 6 from rfl]
        obtain ⟨k₀, hk₀⟩ := exists_noncontact_fin4 hF hsum hbounds
        let A : Finset (Fin 4) := Finset.univ.erase k₀
        let F : Finset (Fin n × Fin n) := A.biUnion fun k => {(u k, u (k + 1)), (u (k + 1), u k)}
        have hsub : ∀ e ∈ {e : Fin n × Fin n | contact X t v e.1 ∧ contact X t v e.2 ∧
            contact X t e.1 e.2}, e ∈ F := by
          rintro ⟨x, y⟩ ⟨hvx, hvy, hxy⟩
          have hm : marked (contact X t) v x y := ⟨hxy.1, hvx, hvy, Or.inl hxy⟩
          obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := marked_adj_in_fan hSt hM155 hu_inj hu_next hm
          · have hne : k ≠ k₀ := fun h => hk₀ (h ▸ hxy)
            exact Finset.mem_biUnion.mpr
              ⟨k, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩, Finset.mem_insert_self _ _⟩
          · have hne : k ≠ k₀ := fun h => hk₀ (h ▸ contact_symm hxy)
            exact Finset.mem_biUnion.mpr
              ⟨k, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hle := ncard_le_finset_card _ F hsub
        have hF_le : F.card ≤ ∑ _k ∈ A, 2 := by
          refine (Finset.card_biUnion_le).trans ?_
          exact Finset.sum_le_sum fun _ _ => Finset.card_le_two
        have hA_card : A.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
        have hsum_eq : (∑ _k ∈ A, 2) = 6 := by
          rw [Finset.sum_const, hA_card]; norm_num
        omega
    · have hem : {e : Fin n × Fin n | contact X t v e.1 ∧ contact X t v e.2 ∧
          contact X t e.1 e.2} = ∅ := by
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hvx, _⟩; exact hv ⟨x, hvx⟩
      rw [hem, Set.ncard_empty]
      split_ifs <;> omega
  · intro v i
    classical
    by_cases hvi : contact X t v i
    · obtain ⟨d, _hd, u, _hd34, hu_inj, hu_mem, hu_next, _, _⟩ :=
        hM154 X t hSt v ⟨i, hvi⟩
      obtain ⟨a, ha⟩ := (hu_mem i).mp hvi
      let F : Finset (Fin n) := {u (a + 1), u (a - 1)}
      have hsub : ∀ j ∈ {j : Fin n | marked (contact X t) v i j}, j ∈ F := by
        intro j hj
        obtain ⟨k, ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩⟩ := marked_adj_in_fan hSt hM155 hu_inj hu_next hj
        · have hka : k = a := hu_inj (hk1.trans ha.symm)
          rw [← hk2, hka]
          exact Finset.mem_insert_self _ _
        · have hka : k + 1 = a := hu_inj (hk2.trans ha.symm)
          have hkeq : k = a - 1 := by rw [← hka, add_sub_cancel_right]
          rw [← hk1, hkeq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hle := ncard_le_finset_card _ F hsub
      have hcard : F.card ≤ 2 := Finset.card_le_two
      exact hle.trans hcard
    · have hem : {j : Fin n | marked (contact X t) v i j} = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hvi', _⟩
        exact hvi hvi'
      rw [hem, Set.ncard_empty]
      omega
  · intro v hv i j l hij hjl hli
    obtain ⟨d, _hd, u, hd34, hu_inj, hu_mem, hu_next, _, _⟩ :=
      hM154 X t hSt v ⟨i, hij.2.1⟩
    have hval := valency_eq_of_fan u hu_inj hu_mem
    rcases hd34 with rfl | rfl
    · omega
    · obtain ⟨a, ha⟩ := (hu_mem i).mp hij.2.1
      obtain ⟨b, hb⟩ := (hu_mem j).mp hjl.2.1
      obtain ⟨c, hc⟩ := (hu_mem l).mp hli.2.1
      obtain ⟨k1, hk1⟩ := marked_adj_in_fan hSt hM155 hu_inj hu_next hij
      obtain ⟨k2, hk2⟩ := marked_adj_in_fan hSt hM155 hu_inj hu_next hjl
      obtain ⟨k3, hk3⟩ := marked_adj_in_fan hSt hM155 hu_inj hu_next hli
      have hab_adj : b = a + 1 ∨ a = b + 1 := by
        rcases hk1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact hu_inj (hb.trans h2.symm) |>.trans (congrArg (· + 1) (hu_inj (h1.trans ha.symm)))
        · right; exact hu_inj (ha.trans h2.symm) |>.trans (congrArg (· + 1) (hu_inj (h1.trans hb.symm)))
      have hbc_adj : c = b + 1 ∨ b = c + 1 := by
        rcases hk2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact hu_inj (hc.trans h2.symm) |>.trans (congrArg (· + 1) (hu_inj (h1.trans hb.symm)))
        · right; exact hu_inj (hb.trans h2.symm) |>.trans (congrArg (· + 1) (hu_inj (h1.trans hc.symm)))
      have hca_adj : a = c + 1 ∨ c = a + 1 := by
        rcases hk3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact hu_inj (ha.trans h2.symm) |>.trans (congrArg (· + 1) (hu_inj (h1.trans hc.symm)))
        · right; exact hu_inj (hc.trans h2.symm) |>.trans (congrArg (· + 1) (hu_inj (h1.trans ha.symm)))
      exact no_triangle_fin4 a b c hab_adj hbc_adj hca_adj

end Sphere.Proofs
