import SphereTasks.Part1TamBase

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

theorem verifiedM152 : M152 := by
  intro n X t hX hMax ht0 hnb
  unfold Blocked at hnb
  push Not at hnb
  obtain ⟨i, ⟨j₀, hj₀ne, hj₀t⟩, v, hvi, hvne, hvle⟩ := hnb
  have hne : Nonempty (Fin n) := ⟨i⟩
  have ht_lt1 : t < 1 := by
    have hneq : X i - X j₀ ≠ 0 := sub_ne_zero.mpr (fun h => hj₀ne (hX.1 h).symm)
    have hpos : 0 < ⟪X i - X j₀, X i - X j₀⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hneq)
    have hXi : ⟪X i, X i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX.2 i, one_pow]
    have hXj : ⟪X j₀, X j₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX.2 j₀, one_pow]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hXi, hXj,
      real_inner_comm (X i) (X j₀), hj₀t] at hpos
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  let gapFn : Fin n → ℝ := fun j => if j ≠ i ∧ ⟪X i, X j⟫ < t then t - ⟪X i, X j⟫ else 1
  have hgap_pos : ∀ j : Fin n, 0 < gapFn j := by
    intro j
    dsimp only [gapFn]
    split_ifs with h
    · linarith
    · norm_num
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty gapFn
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hgap_pos j
  have hm_le : ∀ j : Fin n, j ≠ i → ⟪X i, X j⟫ < t → m ≤ t - ⟪X i, X j⟫ := by
    intro j hjne hjlt
    have := Finset.inf'_le gapFn (Finset.mem_univ j)
    simpa [gapFn, hjne, hjlt] using this
  let ε : ℝ := m / (2 * ‖v‖)
  have hε_pos : 0 < ε := by positivity
  let d : ℝ := Real.sqrt (1 + ε ^ 2 * ‖v‖ ^ 2)
  have hd_sq : d ^ 2 = 1 + ε ^ 2 * ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hd_gt1 : 1 < d := by
    have h1lt : 1 ^ 2 < d ^ 2 := by
      rw [hd_sq]
      have : 0 < ε ^ 2 * ‖v‖ ^ 2 := by positivity
      linarith
    exact (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp h1lt
  have hd_pos : 0 < d := by linarith
  let x' : E := (1 / d) • (X i + ε • v)
  have hx'_norm : ‖x'‖ = 1 := by
    have hsum_sq : ‖X i + ε • v‖ ^ 2 = d ^ 2 := by
      have hvi' : ⟪v, X i⟫ = 0 := by rw [real_inner_comm, hvi]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, hX.2 i, one_pow, hvi, hvi', hd_sq]
      ring
    have hsum_norm : ‖X i + ε • v‖ = d :=
      (sq_eq_sq₀ (norm_nonneg _) hd_pos.le).mp hsum_sq
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hsum_norm, one_div_mul_cancel hd_pos.ne']
  have hinc : ∀ j : Fin n, j ≠ i → ⟪x', X j⟫ < t := by
    intro j hjne
    have hle_t : ⟪X i, X j⟫ ≤ t := by
      rcases lt_or_gt_of_ne hjne with hjlt | hjgt
      · rw [real_inner_comm]; exact hMax.1 j i hjlt
      · exact hMax.1 i j hjgt
    have hnum_le : ⟪X i, X j⟫ + ε * ⟪v, X j⟫ ≤ t := by
      rcases eq_or_lt_of_le hle_t with hjeq | hjlt
      · have hvj : ⟪v, X j⟫ ≤ 0 := hvle j hjne hjeq
        have hmul : ε * ⟪v, X j⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hvj
        rw [hjeq]
        linarith
      · have hcs : ⟪v, X j⟫ ≤ ‖v‖ := by
          have := (le_abs_self ⟪v, X j⟫).trans (abs_real_inner_le_norm v (X j))
          simpa [hX.2 j] using this
        have hgap := hm_le j hjne hjlt
        have hεv : ε * ‖v‖ = m / 2 := by
          dsimp only [ε]
          field_simp [hv_pos.ne']
        have hmul : ε * ⟪v, X j⟫ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_left hcs hε_pos.le
        linarith
    have hinner : ⟪x', X j⟫ = (⟪X i, X j⟫ + ε * ⟪v, X j⟫) / d := by
      dsimp only [x']
      rw [inner_smul_left, conj_trivial, inner_add_left, inner_smul_left, conj_trivial]
      ring
    rw [hinner, div_lt_iff₀ hd_pos]
    nlinarith [hd_gt1, hnum_le, ht0]
  let Y : Points n := Function.update X i x'
  have hY_unit : UnitPoints Y := by
    intro a
    by_cases ha : a = i
    · subst ha; simpa [Y] using hx'_norm
    · simpa [Y, ha] using hX.2 a
  have hY_iso : Isolated Y t := by
    refine ⟨i, fun j hj => ?_⟩
    simpa [Y, hj] using hinc j hj
  have hY_max : MaxLe Y t := by
    intro a b hab
    by_cases ha : a = i
    · subst a
      simpa [Y, hab.ne'] using (hinc b hab.ne').le
    · by_cases hb : b = i
      · subst b
        rw [real_inner_comm]
        simpa [Y, ha] using (hinc a ha).le
      · simpa [Y, ha, hb] using hMax.1 a b hab
  have hY_inj : Function.Injective Y := by
    intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · exact hb.symm
      · exfalso
        have h1 : ⟪Y i, Y b⟫ = 1 := by
          rw [hab, real_inner_self_eq_norm_sq, hY_unit b, one_pow]
        have hlt : ⟪Y i, Y b⟫ < t := by simpa [Y, hb] using hinc b hb
        linarith
    · by_cases hb : b = i
      · subst b
        exfalso
        have h1 : ⟪Y a, Y i⟫ = 1 := by
          rw [hab, real_inner_self_eq_norm_sq, hY_unit i, one_pow]
        rw [real_inner_comm] at h1
        have hlt : ⟪Y i, Y a⟫ < t := by simpa [Y, ha] using hinc a ha
        linarith
      · exact hX.1 (by simpa [Y, ha, hb] using hab)
  have hY_cfg : Configuration Y := ⟨hY_inj, hY_unit⟩
  have hcontacts : contacts Y t < contacts X t := by
    unfold contacts
    let SY : Set (Fin n × Fin n) := {e | e.1 < e.2 ∧ ⟪Y e.1, Y e.2⟫ = t}
    let SX : Set (Fin n × Fin n) := {e | e.1 < e.2 ∧ ⟪X e.1, X e.2⟫ = t}
    change SY.ncard < SX.ncard
    have hsub : SY ⊆ SX := by
      rintro ⟨a, b⟩ ⟨hab, hYt⟩
      have ha : a ≠ i := by
        intro hai
        rw [hai] at hYt hab
        have := hinc b hab.ne'
        have hval : ⟪Y i, Y b⟫ < t := by simpa [Y, hab.ne'] using this
        linarith
      have hb : b ≠ i := by
        intro hbi
        rw [hbi] at hYt hab
        have := hinc a hab.ne
        have hcomm : ⟪Y a, Y i⟫ = ⟪x', X a⟫ := by
          rw [real_inner_comm]
          simp [Y, hab.ne]
        linarith
      exact ⟨hab, by simpa [Y, ha, hb] using hYt⟩
    by_contra hge
    rw [not_lt] at hge
    have heq : SY = SX := Set.eq_of_subset_of_ncard_le hsub hge (Set.toFinite _)
    rcases lt_or_gt_of_ne hj₀ne with hji | hij
    · have hjSX : (j₀, i) ∈ SX := ⟨hji, by rw [real_inner_comm]; exact hj₀t⟩
      have hjSY : (j₀, i) ∈ SY := heq ▸ hjSX
      have hcomm : ⟪Y j₀, Y i⟫ = ⟪x', X j₀⟫ := by
        rw [real_inner_comm]
        simp [Y, hj₀ne]
      have := hinc j₀ hj₀ne
      linarith [hjSY.2]
    · have hjSX : (i, j₀) ∈ SX := ⟨hij, hj₀t⟩
      have hjSY : (i, j₀) ∈ SY := heq ▸ hjSX
      have hval : ⟪Y i, Y j₀⟫ = ⟪x', X j₀⟫ := by simp [Y, hj₀ne]
      have := hinc j₀ hj₀ne
      linarith [hjSY.2]
  exact ⟨Y, hY_cfg, hY_max, hY_iso, hcontacts⟩

end Sphere.Proofs
