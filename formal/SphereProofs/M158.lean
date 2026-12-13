import SphereTasks.Part1TamBase
import SphereTasks.Part1TamLocal

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M158Work

private lemma codeQ_lt_one : codeQ < 1 := by
  have hs : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  dsimp only [codeQ]
  rw [div_lt_one (by linarith)]
  linarith

private lemma contact_symm {n : ℕ} {X : Points n} {t : ℝ} {a b : Fin n}
    (h : contact X t a b) : contact X t b a :=
  ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩

private lemma square_rot1 {n : ℕ} {X : Points n} {t : ℝ} {a b c d : Fin n}
    (h : SquareContact X t a b c d) : SquareContact X t b c d a :=
  ⟨h.2.1, h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1,
    h.2.2.2.2.2.2.2, fun hca => h.2.2.2.2.2.2.1 (contact_symm hca)⟩

private lemma square_swap {n : ℕ} {X : Points n} {t : ℝ} {a b c d : Fin n}
    (h : SquareContact X t a b c d) : SquareContact X t c b a d :=
  ⟨h.1.symm, h.2.1, contact_symm h.2.2.2.1, contact_symm h.2.2.1,
    contact_symm h.2.2.2.2.2.1, contact_symm h.2.2.2.2.1,
    fun hca => h.2.2.2.2.2.2.1 (contact_symm hca), h.2.2.2.2.2.2.2⟩

private lemma turnDet_cyc1 (a b c : E) : turnDet a b c = turnDet b c a := by
  simp only [turnDet]; ring

private lemma turnDet_cyc2 (a b c : E) : turnDet a b c = turnDet c a b := by
  simp only [turnDet]; ring

private lemma turnDet_swap12 (a b c : E) : turnDet a c b = -turnDet a b c := by
  simp only [turnDet]; ring

private lemma turnDet_swap13 (a b c : E) : turnDet c b a = -turnDet a b c := by
  simp only [turnDet]; ring

private lemma turnDet_eq_of_sum_eq {a b c d : E} {lam : ℝ}
    (hsum : a + c = lam • (b + d)) :
    turnDet a b c = lam * turnDet a b d ∧
    turnDet b c d = turnDet a b d ∧
    turnDet c d a = lam * turnDet a b d ∧
    turnDet d a b = turnDet a b d := by
  have hc : c = lam • (b + d) - a := eq_sub_of_add_eq' hsum
  rw [hc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [turnDet, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring)

end M158Work
open M158Work

theorem verifiedM158 (hM153 : M153) (hM154 : M154) (hM155 : M155) : M158 := by
  intro n X t hSt
  have ht0 : 0 < t := hSt.pos
  have ht1 : t < 1 := lt_of_le_of_lt hSt.upper codeQ_lt_one
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    constructor
    · obtain ⟨d, _hd, u, _hd34, hu_inj, _hu_mem, hu_next, _, _⟩ :=
        hM154 X t hSt b ⟨a, contact_symm hab⟩
      obtain ⟨k, hka⟩ := (_hu_mem a).mp (contact_symm hab)
      refine ⟨u (k + 1), (hu_next a (u (k + 1))).mpr ⟨k, hka, rfl⟩, ?_⟩
      intro c hc
      obtain ⟨k', hk'1, hk'2⟩ := (hu_next a c).mp hc
      have hkk' : k' = k := hu_inj (hk'1.trans hka.symm)
      rw [← hk'2, hkk']
    · obtain ⟨d, _hd, u, _hd34, hu_inj, hu_mem, hu_next, _, _⟩ :=
        hM154 X t hSt a ⟨b, hab⟩
      obtain ⟨k, hkb⟩ := (hu_mem b).mp hab
      have hsub_add : (k - 1) + 1 = k := sub_add_cancel k 1
      refine ⟨u (k - 1), (hu_next (u (k - 1)) b).mpr ⟨k - 1, rfl, by rw [hsub_add, hkb]⟩, ?_⟩
      intro c hc
      obtain ⟨k', hk'1, hk'2⟩ := (hu_next c b).mp hc
      have hadd_eq : k' + 1 = k := hu_inj (hk'2.trans hkb.symm)
      have hkk' : k' = k - 1 := by rw [← hadd_eq, add_sub_cancel_right]
      rw [← hk'1, hkk']
  · intro a b c hab hbc hca
    have hac : a ≠ c := hca.1.symm
    have hba : contact X t b a := contact_symm hab
    have hcb : contact X t c b := contact_symm hbc
    rcases hM155 X t hSt a b c hac hba hbc (Or.inl (contact_symm hca)) with
      habc | hcba
    · have hpos1 : 0 < turnDet (X a) (X b) (X c) := habc.2.2.1
      have hpos2 : 0 < turnDet (X b) (X c) (X a) := by rw [← turnDet_cyc1]; exact hpos1
      have hpos3 : 0 < turnDet (X c) (X a) (X b) := by rw [← turnDet_cyc2]; exact hpos1
      have hbca : NextRay X t b c a := by
        rcases hM155 X t hSt b c a hab.1.symm hcb hca (Or.inl (contact_symm hab)) with
          h | h
        · exact h
        · exfalso
          have h0 : 0 < turnDet (X a) (X c) (X b) := h.2.2.1
          rw [turnDet_swap12] at h0
          linarith
      have hcab : NextRay X t c a b := by
        rcases hM155 X t hSt c a b hbc.1.symm (contact_symm hca) hab (Or.inl (contact_symm hbc)) with
          h | h
        · exact h
        · exfalso
          have h0 : 0 < turnDet (X b) (X a) (X c) := h.2.2.1
          rw [turnDet_cyc2, turnDet_swap12] at h0
          linarith
      exact Or.inl ⟨habc, hbca, hcab⟩
    · have hpos1 : 0 < turnDet (X c) (X b) (X a) := hcba.2.2.1
      have hbac : NextRay X t b a c := by
        rcases hM155 X t hSt c a b hbc.1.symm (contact_symm hca) hab (Or.inl (contact_symm hbc)) with
          h | h
        · exfalso
          have h0 : 0 < turnDet (X c) (X a) (X b) := h.2.2.1
          rw [turnDet_cyc2] at h0
          have h1 : turnDet (X c) (X b) (X a) = -turnDet (X b) (X c) (X a) := by
            simp only [turnDet]; ring
          have h2 : turnDet (X b) (X c) (X a) = turnDet (X c) (X a) (X b) := turnDet_cyc1 _ _ _
          linarith
        · exact h
      have hacb : NextRay X t a c b := by
        rcases hM155 X t hSt b c a hab.1.symm hcb hca (Or.inl (contact_symm hab)) with
          h | h
        · exfalso
          have h0 : 0 < turnDet (X b) (X c) (X a) := h.2.2.1
          have h1 : turnDet (X c) (X b) (X a) = -turnDet (X b) (X c) (X a) := by
            simp only [turnDet]; ring
          linarith
        · exact h
      exact Or.inr ⟨hcba, hbac, hacb⟩
  · intro a b c d hsq
    have hm := (hM153 X t hSt.config ht0 ht1 b d hsq.2.1).2 a c hsq.1
      (contact_symm hsq.2.2.1) hsq.2.2.2.2.2.1
      hsq.2.2.2.1 (contact_symm hsq.2.2.2.2.1)
    have hbd_ge : -1 ≤ ⟪X b, X d⟫ := by
      have habs := abs_real_inner_le_norm (X b) (X d)
      rw [hSt.config.2 b, hSt.config.2 d, mul_one] at habs
      exact (abs_le.mp habs).1
    have hac_ge : -1 ≤ ⟪X a, X c⟫ := by
      have habs := abs_real_inner_le_norm (X a) (X c)
      rw [hSt.config.2 a, hSt.config.2 c, mul_one] at habs
      exact (abs_le.mp habs).1
    have hprod_pos : 0 < (1 + ⟪X b, X d⟫) * (1 + ⟪X a, X c⟫) := by
      rw [hm.2]; positivity
    have h1bd_pos : 0 < 1 + ⟪X b, X d⟫ := by nlinarith [hbd_ge, hac_ge, hprod_pos]
    let lam : ℝ := 2 * t / (1 + ⟪X b, X d⟫)
    have hlam_pos : 0 < lam := div_pos (by linarith) h1bd_pos
    obtain ⟨hd_abc, hd_bcd, hd_cda, hd_dab⟩ := turnDet_eq_of_sum_eq hm.1
    have hsq1 := square_rot1 hsq
    have hsq2 := square_rot1 hsq1
    have hsq3 := square_rot1 hsq2
    have h0 := hM155 X t hSt a b c hsq.1 (contact_symm hsq.2.2.1) hsq.2.2.2.1 (Or.inr ⟨d, hsq⟩)
    have h1 := hM155 X t hSt b c d hsq1.1 (contact_symm hsq1.2.2.1) hsq1.2.2.2.1 (Or.inr ⟨a, hsq1⟩)
    have h2 := hM155 X t hSt c d a hsq2.1 (contact_symm hsq2.2.2.1) hsq2.2.2.2.1 (Or.inr ⟨b, hsq2⟩)
    have h3 := hM155 X t hSt d a b hsq3.1 (contact_symm hsq3.2.2.1) hsq3.2.2.2.1 (Or.inr ⟨c, hsq3⟩)
    have hdet_ne : turnDet (X a) (X b) (X d) ≠ 0 := by
      intro hz
      rcases h0 with h | h
      · have hp := h.2.2.1; rw [hd_abc, hz, mul_zero] at hp; exact lt_irrefl 0 hp
      · have hp := h.2.2.1; rw [turnDet_swap13, hd_abc, hz, mul_zero, neg_zero] at hp
        exact lt_irrefl 0 hp
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · have hp_abc : turnDet (X a) (X b) (X c) < 0 := by rw [hd_abc]; nlinarith
      have hp_bcd : turnDet (X b) (X c) (X d) < 0 := by rw [hd_bcd]; exact hneg
      have hp_cda : turnDet (X c) (X d) (X a) < 0 := by rw [hd_cda]; nlinarith
      have hp_dab : turnDet (X d) (X a) (X b) < 0 := by rw [hd_dab]; exact hneg
      right
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases h0 with h | h
        · exfalso; linarith [h.2.2.1]
        · exact h
      · rcases h3 with h | h
        · exfalso; linarith [h.2.2.1]
        · exact h
      · rcases h2 with h | h
        · exfalso; linarith [h.2.2.1]
        · exact h
      · rcases h1 with h | h
        · exfalso; linarith [h.2.2.1]
        · exact h
    · have hp_abc : 0 < turnDet (X a) (X b) (X c) := by rw [hd_abc]; exact mul_pos hlam_pos hpos
      have hp_bcd : 0 < turnDet (X b) (X c) (X d) := by rw [hd_bcd]; exact hpos
      have hp_cda : 0 < turnDet (X c) (X d) (X a) := by rw [hd_cda]; exact mul_pos hlam_pos hpos
      have hp_dab : 0 < turnDet (X d) (X a) (X b) := by rw [hd_dab]; exact hpos
      left
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases h0 with h | h
        · exact h
        · exfalso; have h' := h.2.2.1; rw [turnDet_swap13] at h'; linarith
      · rcases h1 with h | h
        · exact h
        · exfalso; have h' := h.2.2.1; rw [turnDet_swap13] at h'; linarith
      · rcases h2 with h | h
        · exact h
        · exfalso; have h' := h.2.2.1; rw [turnDet_swap13] at h'; linarith
      · rcases h3 with h | h
        · exact h
        · exfalso; have h' := h.2.2.1; rw [turnDet_swap13] at h'; linarith

end Sphere.Proofs
