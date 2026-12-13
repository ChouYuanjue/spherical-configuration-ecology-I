import SphereTasks.Part3

noncomputable section

open scoped BigOperators ComplexConjugate

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M330Work

private lemma norm_nodeCoeff_compl (z : Fin 8 → ℂ) (hz : ∀ i : Fin 8, ‖z i‖ = 1)
    {k : ℕ} (hk : k ≤ 8) :
    ‖nodeCoeff z k‖ = ‖nodeCoeff z (8 - k)‖ := by
  let P : ℂ := ∏ i : Fin 8, z i
  have hPnorm : ‖P‖ = 1 := by
    dsimp [P]
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => hz i
  have hPne : P ≠ 0 := fun h => by rw [h, norm_zero] at hPnorm; norm_num at hPnorm
  have hzne : ∀ i : Fin 8, z i ≠ 0 := fun i h => by
    have := hz i; rw [h, norm_zero] at this; norm_num at this
  have hconj : ∀ i : Fin 8, starRingEnd ℂ (z i) = (z i)⁻¹ := by
    intro i
    apply eq_inv_of_mul_eq_one_right
    have hm : z i * starRingEnd ℂ (z i) = ↑(Complex.normSq (z i)) := Complex.mul_conj (z i)
    rw [Complex.normSq_eq_norm_sq, hz i] at hm
    simpa only [one_pow, Complex.ofReal_one] using hm
  have hprod_compl :
      ∀ s : Finset (Fin 8), P * starRingEnd ℂ (∏ i ∈ s, z i) = ∏ i ∈ sᶜ, z i := by
    intro s
    rw [map_prod]
    simp_rw [hconj, Finset.prod_inv_distrib]
    have hmul : (∏ i ∈ s, z i) * (∏ i ∈ sᶜ, z i) = P := by
      simpa only [P] using Finset.prod_mul_prod_compl s z
    have hsnz : (∏ i ∈ s, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hzne i
    rw [← hmul, mul_comm (∏ i ∈ s, z i) (∏ i ∈ sᶜ, z i), mul_assoc, mul_inv_cancel₀ hsnz,
      mul_one]
  have hsum :
      P * starRingEnd ℂ (∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard (8 - k),
          ∏ i ∈ s, z i) =
        ∑ t ∈ (Finset.univ : Finset (Fin 8)).powersetCard k, ∏ i ∈ t, z i := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun s _ => sᶜ) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, hs.2]
      omega
    · intro s₁ _ s₂ _ h
      exact compl_inj_iff.mp h
    · intro t ht
      refine ⟨tᶜ, ?_, compl_compl t⟩
      rw [Finset.mem_powersetCard] at ht ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, ht.2]
    · intro s _
      exact hprod_compl s
  have hnorm_sum :
      ‖∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard (8 - k), ∏ i ∈ s, z i‖ =
        ‖∑ t ∈ (Finset.univ : Finset (Fin 8)).powersetCard k, ∏ i ∈ t, z i‖ := by
    calc ‖∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard (8 - k), ∏ i ∈ s, z i‖
        = ‖starRingEnd ℂ (∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard (8 - k),
            ∏ i ∈ s, z i)‖ := (Complex.norm_conj _).symm
      _ = 1 * ‖starRingEnd ℂ (∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard (8 - k),
            ∏ i ∈ s, z i)‖ := (one_mul _).symm
      _ = ‖P‖ * ‖starRingEnd ℂ (∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard (8 - k),
            ∏ i ∈ s, z i)‖ := by rw [hPnorm]
      _ = ‖P * starRingEnd ℂ (∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard (8 - k),
            ∏ i ∈ s, z i)‖ := (norm_mul _ _).symm
      _ = ‖∑ t ∈ (Finset.univ : Finset (Fin 8)).powersetCard k, ∏ i ∈ t, z i‖ := by rw [hsum]
  dsimp [nodeCoeff]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow,
    one_mul, one_mul, Nat.sub_sub_self hk]
  exact hnorm_sum

private lemma prod_sub_eq_nodeCoeff_sum (z : Fin 8 → ℂ) (w : ℂ) :
    (∏ j : Fin 8, (w - z j)) = ∑ k ∈ Finset.range 9, nodeCoeff z k * w ^ k := by
  have hadd : (∏ j : Fin 8, (w - z j)) = ∏ j : Fin 8, (-z j + w) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [hadd, Finset.prod_add]
  have huniv :
      (Finset.univ : Finset (Fin 8)).powerset =
        (Finset.range 9).biUnion fun m => (Finset.univ : Finset (Fin 8)).powersetCard m := by
    ext s
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hs
      refine ⟨s.card, Nat.lt_succ_of_le ?_, hs, rfl⟩
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ s
    · rintro ⟨_, _, hs, _⟩
      exact hs
  have hsplit :
      (∑ s ∈ (Finset.univ : Finset (Fin 8)).powerset,
          (∏ j ∈ s, -z j) * (∏ j ∈ Finset.univ \ s, w)) =
        ∑ m ∈ Finset.range 9,
          ∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard m,
            (∏ j ∈ s, -z j) * (∏ j ∈ Finset.univ \ s, w) := by
    rw [huniv, Finset.sum_biUnion]
    intro a _ b _ hab
    change Disjoint ((Finset.univ : Finset (Fin 8)).powersetCard a)
      ((Finset.univ : Finset (Fin 8)).powersetCard b)
    rw [Finset.disjoint_left]
    intro s hsa hsb
    rw [Finset.mem_powersetCard] at hsa hsb
    exact hab (hsa.2.symm.trans hsb.2)
  rw [hsplit]
  conv_rhs => rw [← Finset.sum_range_reflect (fun m => nodeCoeff z m * w ^ m) 9]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm8 : m ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm9 : 9 - 1 - m = 8 - m := by omega
  have hpow_idx : 8 - (8 - m) = m := Nat.sub_sub_self hm8
  rw [hm9]
  dsimp [nodeCoeff]
  rw [hpow_idx, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  have hcard_compl : (Finset.univ \ s).card = 8 - m := by
    rw [show Finset.univ \ s = sᶜ from rfl, Finset.card_compl, Fintype.card_fin, hs.2]
  have hprod_neg : (∏ j ∈ s, -z j) = (-1 : ℂ) ^ m * ∏ j ∈ s, z j := by
    calc ∏ j ∈ s, -z j = ∏ j ∈ s, (-1 : ℂ) * z j := Finset.prod_congr rfl fun j _ => neg_eq_neg_one_mul _
      _ = (∏ _j ∈ s, (-1 : ℂ)) * ∏ j ∈ s, z j := Finset.prod_mul_distrib
      _ = (-1 : ℂ) ^ s.card * ∏ j ∈ s, z j := by rw [Finset.prod_const]
      _ = (-1 : ℂ) ^ m * ∏ j ∈ s, z j := by rw [hs.2]
  have hprod_w : (∏ _j ∈ Finset.univ \ s, w) = w ^ (8 - m) := by
    rw [Finset.prod_const, hcard_compl]
  rw [hprod_neg, hprod_w]

end M330Work
open M330Work

theorem verifiedM330 (hM329 : M329) : M330 := by
  intro Y a b z hcfg hd3 hconic
  rcases hconic with ⟨ha, hb, hab, hinv, hinj, hpts⟩
  have hz_norm : ∀ i : Fin 8, ‖z i‖ = 1 := fun i => (hpts i).1
  have hz_ne : ∀ i : Fin 8, z i ≠ 0 := fun i h => by
    have := hz_norm i; rw [h, norm_zero] at this; norm_num at this
  let B : ℝ := (a ^ 2 - b ^ 2) / 4
  let C : ℝ := 1 + (a ^ 2 + b ^ 2) / 2
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb
  have hsum_eq_prod : a ^ 2 * b ^ 2 = a ^ 2 + b ^ 2 := by
    have ha2_ne : a ^ 2 ≠ 0 := ha2_pos.ne'
    have hb2_ne : b ^ 2 ≠ 0 := hb2_pos.ne'
    field_simp [ha2_ne, hb2_ne] at hinv
    linarith only [hinv]
  have ha2_ne_b2 : a ^ 2 ≠ b ^ 2 := by
    intro h
    have hsq : a = b := by nlinarith only [ha, hb, h]
    exact hab hsq
  have hdiff_pos : 0 < (a ^ 2 - b ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha2_ne_b2)
  have hC_gt3 : 3 < C := by
    have hmul : (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2 - 4) = (a ^ 2 - b ^ 2) ^ 2 := by
      linear_combination 4 * hsum_eq_prod
    have hgt4 : 4 < a ^ 2 + b ^ 2 := by
      nlinarith only [ha2_pos, hb2_pos, hdiff_pos, hmul]
    dsimp [C]
    linarith only [hgt4]
  have h4B2 : 4 * B ^ 2 = (C - 1) * (C - 3) := by
    dsimp [B, C]
    linear_combination -hsum_eq_prod
  have hB_ne : B ≠ 0 := by
    intro hB
    have hprod0 : (C - 1) * (C - 3) = 0 := by
      rw [← h4B2, hB]
      ring
    rcases mul_eq_zero.mp hprod0 with h1 | h3
    · linarith only [hC_gt3, h1]
    · linarith only [hC_gt3, h3]
  obtain ⟨⟨K, hKne, hK⟩, hp3, hp5⟩ := hM329 Y a b z hcfg hd3
    ⟨ha, hb, hab, hinv, hinj, hpts⟩
  change 120 * (B : ℂ) ^ 2 * nodeCoeff z 3 =
    20 * (B : ℂ) * (11 * (C : ℂ) - 24) * nodeCoeff z 1 at hp3
  change 120 * (B : ℂ) ^ 2 * nodeCoeff z 5 =
    (146 * (C : ℂ) ^ 2 - 564 * (C : ℂ) + 459) * nodeCoeff z 1 at hp5
  have hp35 : ‖nodeCoeff z 3‖ = ‖nodeCoeff z 5‖ := by
    simpa only [show 8 - 3 = 5 by norm_num] using norm_nodeCoeff_compl z hz_norm (by norm_num)
  have hp17 : ‖nodeCoeff z 1‖ = ‖nodeCoeff z 7‖ := by
    simpa only [show 8 - 1 = 7 by norm_num] using norm_nodeCoeff_compl z hz_norm (by norm_num)
  have hnorm_cast : ∀ r : ℝ, ‖(r : ℂ)‖ ^ 2 = r ^ 2 := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hLHS_eq : ‖120 * (B : ℂ) ^ 2 * nodeCoeff z 3‖ ^ 2 =
      ‖120 * (B : ℂ) ^ 2 * nodeCoeff z 5‖ ^ 2 := by
    simp only [norm_mul, hp35]
  rw [hp3, hp5] at hLHS_eq
  have hR1 :
      ‖20 * (B : ℂ) * (11 * (C : ℂ) - 24) * nodeCoeff z 1‖ ^ 2 =
        400 * B ^ 2 * (11 * C - 24) ^ 2 * ‖nodeCoeff z 1‖ ^ 2 := by
    have hcoe : (20 * (B : ℂ) * (11 * (C : ℂ) - 24) : ℂ) = ((20 * B * (11 * C - 24) : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, mul_pow, hcoe, hnorm_cast]
    ring
  have hR2 :
      ‖(146 * (C : ℂ) ^ 2 - 564 * (C : ℂ) + 459) * nodeCoeff z 1‖ ^ 2 =
        (146 * C ^ 2 - 564 * C + 459) ^ 2 * ‖nodeCoeff z 1‖ ^ 2 := by
    have hcoe : ((146 * (C : ℂ) ^ 2 - 564 * (C : ℂ) + 459) : ℂ) =
        ((146 * C ^ 2 - 564 * C + 459 : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, mul_pow, hcoe, hnorm_cast]
  rw [hR1, hR2] at hLHS_eq
  have hpoly :
      (146 * C ^ 2 - 564 * C + 459) ^ 2 - 400 * B ^ 2 * (11 * C - 24) ^ 2 =
        (4 * C - 3) ^ 2 * (576 * (C - 3) ^ 2 + 352 * (C - 3) + 81) := by
    calc (146 * C ^ 2 - 564 * C + 459) ^ 2 - 400 * B ^ 2 * (11 * C - 24) ^ 2
        = (146 * C ^ 2 - 564 * C + 459) ^ 2 - 100 * (4 * B ^ 2) * (11 * C - 24) ^ 2 := by ring
      _ = (146 * C ^ 2 - 564 * C + 459) ^ 2 -
            100 * ((C - 1) * (C - 3)) * (11 * C - 24) ^ 2 := by rw [h4B2]
      _ = (4 * C - 3) ^ 2 * (576 * (C - 3) ^ 2 + 352 * (C - 3) + 81) := by ring
  have hpos_coeff : 0 < (146 * C ^ 2 - 564 * C + 459) ^ 2 - 400 * B ^ 2 * (11 * C - 24) ^ 2 := by
    rw [hpoly]
    have h1 : 0 < (4 * C - 3) ^ 2 := sq_pos_of_pos (by linarith only [hC_gt3])
    have h2 : 0 < 576 * (C - 3) ^ 2 + 352 * (C - 3) + 81 := by
      nlinarith only [hC_gt3]
    exact mul_pos h1 h2
  have hp1_norm0 : ‖nodeCoeff z 1‖ = 0 := by
    have hzero :
        ((146 * C ^ 2 - 564 * C + 459) ^ 2 - 400 * B ^ 2 * (11 * C - 24) ^ 2) *
          ‖nodeCoeff z 1‖ ^ 2 = 0 := by
      linarith only [hLHS_eq]
    have hsq0 : ‖nodeCoeff z 1‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h hpos_coeff.ne'
      · exact h
    exact sq_eq_zero_iff.mp hsq0
  have hp1 : nodeCoeff z 1 = 0 := norm_eq_zero.mp hp1_norm0
  have hp7 : nodeCoeff z 7 = 0 := by
    apply norm_eq_zero.mp
    rw [← hp17, hp1_norm0]
  have h120B2_ne : (120 * (B : ℂ) ^ 2 : ℂ) ≠ 0 := by
    have hcoe : (120 * (B : ℂ) ^ 2 : ℂ) = ((120 * B ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcoe, Complex.ofReal_ne_zero]
    positivity
  have hp3_0 : nodeCoeff z 3 = 0 := by
    rw [hp1, mul_zero] at hp3
    exact (mul_eq_zero.mp hp3).resolve_left h120B2_ne
  have hp5_0 : nodeCoeff z 5 = 0 := by
    rw [hp1, mul_zero] at hp5
    exact (mul_eq_zero.mp hp5).resolve_left h120B2_ne
  have hexists_opp : ∀ i : Fin 8, ∃ j : Fin 8, z j = -z i := by
    intro i
    have hpos_prod : (∏ j : Fin 8, (z i - z j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have heven : (∏ j : Fin 8, (-z i - z j)) = ∏ j : Fin 8, (z i - z j) := by
      rw [prod_sub_eq_nodeCoeff_sum z (-z i), prod_sub_eq_nodeCoeff_sum z (z i)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hp1, hp3_0, hp5_0, hp7]
      ring
    have hneg_prod : (∏ j : Fin 8, (-z i - z j)) = 0 := heven.trans hpos_prod
    rcases Finset.prod_eq_zero_iff.mp hneg_prod with ⟨j, _, hj⟩
    exact ⟨j, by linear_combination -hj⟩
  let opp : Fin 8 → Fin 8 := fun i => Classical.choose (hexists_opp i)
  have hopp_spec : ∀ i : Fin 8, z (opp i) = -z i :=
    fun i => Classical.choose_spec (hexists_opp i)
  have hopp_invol : ∀ i : Fin 8, opp (opp i) = i := fun i =>
    hinj (by rw [hopp_spec, hopp_spec, neg_neg])
  have hopp_inj : Function.Injective opp := fun a b hab => by
    rw [← hopp_invol a, ← hopp_invol b, hab]
  have hopp_deriv : ∀ i : Fin 8, nodeDeriv z (opp i) = -nodeDeriv z i := by
    intro i
    dsimp [nodeDeriv]
    have hbij :
        (∏ j ∈ Finset.univ.erase (opp i), (z (opp i) - z j)) =
          ∏ k ∈ Finset.univ.erase i, (z (opp i) - z (opp k)) := by
      refine (Finset.prod_bij (fun k _ => opp k) ?_ ?_ ?_ fun _ _ => rfl).symm
      · intro k hk
        rw [Finset.mem_erase] at hk ⊢
        exact ⟨fun h => hk.1 (hopp_inj h), Finset.mem_univ _⟩
      · intro k₁ _ k₂ _ h
        exact hopp_inj h
      · intro j hj
        rw [Finset.mem_erase] at hj
        refine ⟨opp j, Finset.mem_erase.mpr ⟨fun h => hj.1 (by rw [← h, hopp_invol]), Finset.mem_univ _⟩,
          hopp_invol j⟩
    rw [hbij]
    have hterm : ∀ k ∈ Finset.univ.erase i, (z (opp i) - z (opp k)) = -(z i - z k) := by
      intro k _
      rw [hopp_spec i, hopp_spec k]
      ring
    rw [Finset.prod_congr rfl hterm]
    calc ∏ k ∈ Finset.univ.erase i, -(z i - z k)
        = ∏ k ∈ Finset.univ.erase i, (-1 : ℂ) * (z i - z k) :=
            Finset.prod_congr rfl fun k _ => neg_eq_neg_one_mul _
      _ = (∏ _k ∈ Finset.univ.erase i, (-1 : ℂ)) * ∏ k ∈ Finset.univ.erase i, (z i - z k) :=
            Finset.prod_mul_distrib
      _ = (-1 : ℂ) ^ (Finset.univ.erase i).card * ∏ k ∈ Finset.univ.erase i, (z i - z k) := by
            rw [Finset.prod_const]
      _ = -∏ k ∈ Finset.univ.erase i, (z i - z k) := by
            have hcard : (Finset.univ.erase i).card = 7 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            rw [hcard]
            norm_num
  have hderiv_ne : ∀ i : Fin 8, nodeDeriv z i ≠ 0 := by
    intro i
    rw [nodeDeriv, Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_erase] at hj
    exact sub_ne_zero.mpr (fun h => hj.1 (hinj h.symm))
  have hY2_eq : ∀ i : Fin 8, Y (opp i) 2 = Y i 2 := by
    intro i
    have hi := hK i
    have ho := hK (opp i)
    rw [hopp_deriv i, hopp_spec i] at ho
    have hcubeC : ((Y (opp i) 2 : ℂ) ^ 3) * nodeDeriv z i = ((Y i 2 : ℂ) ^ 3) * nodeDeriv z i := by
      linear_combination -ho - hi
    have hcubeC' : (Y (opp i) 2 : ℂ) ^ 3 = (Y i 2 : ℂ) ^ 3 :=
      mul_right_cancel₀ (hderiv_ne i) hcubeC
    have hcubeR : Y (opp i) 2 ^ 3 = Y i 2 ^ 3 := by
      exact Complex.ofReal_inj.mp (by push_cast; exact hcubeC')
    exact (by decide : Odd 3).pow_injective hcubeR
  have hht : ∀ i : Fin 8, halfTurn (xyz 0 0 1) (Y i) = Y (opp i) := by
    intro i
    ext k
    have hre : (z (opp i)).re = -(z i).re := by rw [hopp_spec, Complex.neg_re]
    have him : (z (opp i)).im = -(z i).im := by rw [hopp_spec, Complex.neg_im]
    have hinner : inner ℝ (Y i) (xyz 0 0 1) = Y i 2 := by
      rw [PiLp.inner_apply]
      simp [xyz, Fin.sum_univ_three]
    dsimp only [halfTurn]
    rw [hinner]
    fin_cases k
    · simp [xyz, (hpts i).2.2.1, (hpts (opp i)).2.2.1, hre, hY2_eq i]
    · simp [xyz, (hpts i).2.2.2, (hpts (opp i)).2.2.2, him, hY2_eq i]
    · simp [xyz, hY2_eq i]; ring
  rw [Preserves]
  ext p
  constructor
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    exact ⟨opp i, (hht i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Y (opp i), ⟨opp i, rfl⟩, by rw [hht (opp i), hopp_invol i]⟩

end Sphere.Proofs
