import SphereWork.M566.Core
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
open Filter Set
open scoped RealInnerProductSpace BigOperators Topology

namespace Sphere.Proofs
open Sphere.Tasks
namespace M566Work

lemma sum_cHf_pairs (H : ℝ) (F : Fin 7 × Fin 7 → ℝ) :
    (∑ p ∈ pairs7, cHf H p * F p) =
      ∑ p : Fin 7 × Fin 7, cHf H p * F p := by
  refine Finset.sum_subset (Finset.subset_univ pairs7) fun p _ hp => ?_
  have hnot : ¬ p.1 < p.2 := by
    intro h
    exact hp (mem_pairs7.mpr h)
  simp [cHf, hnot]

lemma local_quadratic (hM320 : M320) (hM322 : M322) (hM325 : M325) :
    ∃ H0 r : ℝ, 0 < r ∧ ∀ H ≥ H0, ∀ X : Points 7, design7 X →
      dist (shape X) (shape reference7) < r →
        Energy (dot (designForce H)) reference7 +
            (dist (shape X) (shape reference7))^2 ≤
          Energy (dot (designForce H)) X := by
  obtain ⟨c0, r0, hc0, hr0, hlin⟩ := hM325.2.2.2
  obtain ⟨η, hηpos, hgap⟩ := inactive_gap hM320
  obtain ⟨C, hCnonneg, hCbound⟩ := uniform_weight_factor_bound
  refine ⟨2 * (70 * C + 49 + 1) / c0^2, min r0 (min 1 (η / 8)), ?_, ?_⟩
  · exact lt_min hr0 (lt_min zero_lt_one (by positivity))
  intro H hH
  have hHpos : 0 < H := by
    have h1 : 0 < 2 * (70 * C + 49 + 1) / c0^2 := by positivity
    linarith
  intro X hXdes hXd
  let d := dist (shape X) (shape reference7)
  by_cases hd0 : d = 0
  · have hshape : shape X = shape reference7 := dist_eq_zero.mp hd0
    have hE : Energy (dot (designForce H)) X =
        Energy (dot (designForce H)) reference7 :=
      energy_shape_eq (designForce H) hshape
    rw [hE]
    simp [d, hd0]
  · have hdpos : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hd_r0 : d < r0 := lt_of_lt_of_le hXd (min_le_left _ _)
    have hd_one : d < 1 := lt_of_lt_of_le hXd (le_trans (min_le_right _ _) (min_le_left _ _))
    have hd_eta : d < η / 8 :=
      lt_of_lt_of_le hXd (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨Y, hYdes, hYshape, hYclose⟩ := match_ref7 X hXdes
    let v : P7 := fun i => d⁻¹ • (Y i - reference7 i)
    have hvnorm : ∀ i, ‖v i‖ ≤ 1 := by
      intro i
      have h := hYclose i
      change ‖d⁻¹ • (Y i - reference7 i)‖ ≤ 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hdpos.le]
      rw [inv_mul_le_iff₀ hdpos]
      simpa using h
    have hYeq : Y = near7 v d := by
      funext i
      simp only [near7, v, PiLp.add_apply, PiLp.smul_apply]
      rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
      abel
    have hmaxlin : qRef + c0 * d ≤ maxDot Y := by
      have h := hlin Y hYdes (by rw [hYshape]; exact hd_r0)
      simpa [d, hYshape] using h
    obtain ⟨p, hp_mem, hp_max⟩ := exists_max_pair Y
    have hpij : p.1 < p.2 := mem_pairs7.mp hp_mem
    let s := dGram Y p.1 p.2 - qRef
    have hs_ge : c0 * d ≤ s := by
      dsimp [s]
      linarith [hp_max, hmaxlin]
    have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos hc0 hdpos) hs_ge
    have hp_active : isActive p.1 p.2 := by
      by_contra hna
      have hgap_p : dGram reference7 p.1 p.2 ≤ qRef - η := hgap p.1 p.2 hpij hna
      have hdgn := dGram_near v d p.1 p.2
      have hYp : dGram Y p.1 p.2 =
          dGram reference7 p.1 p.2 + d * edgeD reference7 v p.1 p.2 +
            d^2 * dGram v p.1 p.2 := by
        conv_lhs => rw [hYeq]
        exact hdgn
      have ha := edgeD_unit_bound hM320 hvnorm p.1 p.2
      have hb : |dGram v p.1 p.2| ≤ 1 := dGram_unit_bound hvnorm p.1 p.2
      have hbound : d * edgeD reference7 v p.1 p.2 + d^2 * dGram v p.1 p.2 ≤ η / 2 := by
        have h1 : d * edgeD reference7 v p.1 p.2 ≤ 2 * d := by
          have := (abs_le.mp ha).2
          nlinarith
        have h2 : d^2 * dGram v p.1 p.2 ≤ d^2 := by
          have : dGram v p.1 p.2 ≤ 1 := (abs_le.mp hb).2
          nlinarith [sq_nonneg d]
        have hd2 : d^2 ≤ d := by nlinarith [hdpos, hd_one]
        nlinarith
      have hle : dGram Y p.1 p.2 ≤ qRef - η / 2 := by
        rw [hYp]
        linarith
      have hge : qRef < dGram Y p.1 p.2 := by
        dsimp [s] at hs_pos
        linarith
      linarith
    have hp_t0 : dGram reference7 p.1 p.2 = qRef :=
      (active_iff_dGram_eq hM320 hpij).mpr hp_active
    let δ : Fin 7 × Fin 7 → ℝ := fun q => dGram Y q.1 q.2 - dGram reference7 q.1 q.2
    have hδp : δ p = s := by simp [δ, s, hp_t0]
    -- Exponential lower bound termwise
    have hterm (q : Fin 7 × Fin 7) (hq : q ∈ pairs7) :
        Real.exp (H * (dGram Y q.1 q.2 - qRef)) -
            Real.exp (H * (dGram reference7 q.1 q.2 - qRef)) ≥
          cHf H q * (H * δ q) + (if q = p then H^2 * s^2 / 2 else 0) := by
      by_cases hqp : q = p
      · subst q
        have hw : cHf H p = 1 := by
          simp [cHf, hpij, hp_t0]
        rw [hw, hδp]
        have heq : dGram Y p.1 p.2 - qRef = s := rfl
        have heq0 : dGram reference7 p.1 p.2 - qRef = 0 := by rw [hp_t0]; ring
        rw [heq, heq0, mul_zero, Real.exp_zero]
        have hquad := exp_ge_quadratic (H * s)
        have hmax : max (H * s) 0 = H * s := max_eq_left (mul_nonneg hHpos.le hs_pos.le)
        rw [hmax] at hquad
        simp only [ite_true]
        nlinarith
      · have hlinE := Real.add_one_le_exp (H * δ q)
        have hw : cHf H q = Real.exp (H * (dGram reference7 q.1 q.2 - qRef)) := by
          unfold cHf
          have hlt : q.1 < q.2 := mem_pairs7.mp hq
          simp [hlt]
        have hsplit : H * (dGram Y q.1 q.2 - qRef) =
            H * (dGram reference7 q.1 q.2 - qRef) + H * δ q := by
          unfold δ; ring
        have hcalc : Real.exp (H * (dGram Y q.1 q.2 - qRef)) -
              Real.exp (H * (dGram reference7 q.1 q.2 - qRef)) ≥
            cHf H q * (H * δ q) := by
          calc Real.exp (H * (dGram Y q.1 q.2 - qRef)) -
                Real.exp (H * (dGram reference7 q.1 q.2 - qRef))
              = Real.exp (H * (dGram reference7 q.1 q.2 - qRef)) *
                  (Real.exp (H * δ q) - 1) := by
                rw [hsplit, Real.exp_add]; ring
            _ ≥ cHf H q * (H * δ q) := by
                rw [hw]
                have he := Real.exp_pos (H * (dGram reference7 q.1 q.2 - qRef))
                nlinarith [mul_le_mul_of_nonneg_left hlinE he.le]
        simpa [hqp] using hcalc
    have hsum_term :
        Esum H Y - Esum H reference7 ≥
          H * (∑ q ∈ pairs7, cHf H q * δ q) + H^2 * s^2 / 2 := by
      unfold Esum
      rw [← Finset.sum_sub_distrib]
      have hsum := Finset.sum_le_sum fun q hq => hterm q hq
      have hsplit := Finset.sum_add_distrib (s := pairs7)
        (f := fun q => cHf H q * (H * δ q))
        (g := fun q => if q = p then H^2 * s^2 / 2 else 0)
      rw [hsplit] at hsum
      have hpind : ∑ q ∈ pairs7, (if q = p then H^2 * s^2 / 2 else 0) = H^2 * s^2 / 2 := by
        simp [Finset.sum_ite_eq, hp_mem]
      have hfac : (∑ q ∈ pairs7, cHf H q * (H * δ q)) =
          H * (∑ q ∈ pairs7, cHf H q * δ q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
      rw [hpind, hfac] at hsum
      exact hsum
    -- bound the linear sum
    let L := ∑ q : Fin 7 × Fin 7, cHf H q * edgeD reference7 v q.1 q.2
    let B := ∑ q : Fin 7 × Fin 7, cHf H q * dGram v q.1 q.2
    have hL : |L| ≤ C * 70 * d := by
      have hb : |∑ q : Fin 7 × Fin 7, cHf H q * edgeD reference7 v q.1 q.2| ≤
          C * ‖Jmap v‖ := by
        simpa using hCbound (cHf H) (1 : ℝ) zero_le_one
          (abs_cHf_le_one hM320 hHpos.le) (weighted_cHf_zero hM322 H) v
      have hJ : ‖Jmap v‖ ≤ 70 * d := by
        refine Jmap_near_bound hM320 hdpos hvnorm ?_
        rwa [← hYeq]
      calc |L| = |∑ q : Fin 7 × Fin 7, cHf H q * edgeD reference7 v q.1 q.2| := rfl
        _ ≤ C * ‖Jmap v‖ := hb
        _ ≤ C * (70 * d) := mul_le_mul_of_nonneg_left hJ hCnonneg
        _ = C * 70 * d := by ring
    have hB : |B| ≤ 49 := by
      calc |B| ≤ ∑ q : Fin 7 × Fin 7, |cHf H q * dGram v q.1 q.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q : Fin 7 × Fin 7, (1 : ℝ) := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [abs_mul]
            have h1 := abs_cHf_le_one hM320 hHpos.le q
            have h2 : |dGram v q.1 q.2| ≤ 1 := dGram_unit_bound hvnorm q.1 q.2
            nlinarith [abs_nonneg (cHf H q), abs_nonneg (dGram v q.1 q.2)]
        _ = 49 := by simp
    have hlin_sum : (∑ q ∈ pairs7, cHf H q * δ q) = d * L + d^2 * B := by
      have hδeq : ∀ q : Fin 7 × Fin 7,
          cHf H q * δ q = cHf H q *
            (d * edgeD reference7 v q.1 q.2 + d^2 * dGram v q.1 q.2) := by
        intro q
        have hnear := dGram_near v d q.1 q.2
        have hYe : dGram Y q.1 q.2 = dGram (near7 v d) q.1 q.2 := by rw [← hYeq]
        unfold δ
        rw [hYe, hnear]
        ring
      simp_rw [hδeq]
      rw [sum_cHf_pairs H (fun q => d * edgeD reference7 v q.1 q.2 + d^2 * dGram v q.1 q.2)]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ q : Fin 7 × Fin 7, cHf H q * (d * edgeD reference7 v q.1 q.2)) = d * L := by
        dsimp [L]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      have h2 : (∑ q : Fin 7 × Fin 7, cHf H q * (d^2 * dGram v q.1 q.2)) = d^2 * B := by
        dsimp [B]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [h1, h2]
    have hEL := energy_designForce_eq H Y
    have hER := energy_designForce_eq H reference7
    have hdiff : Energy (dot (designForce H)) Y -
        Energy (dot (designForce H)) reference7 = (Esum H Y - Esum H reference7) / H := by
      rw [hEL, hER]
      ring
    have hEnergy : Energy (dot (designForce H)) Y -
        Energy (dot (designForce H)) reference7 ≥ d^2 := by
      rw [hdiff]
      have hLlow : d * L ≥ -(70 * C * d^2) := by
        have h1 := (abs_le.mp hL).1
        calc d * L ≥ d * (-(C * 70 * d)) := mul_le_mul_of_nonneg_left h1 hdpos.le
          _ = -(70 * C * d^2) := by ring
      have hBlow : d^2 * B ≥ -(49 * d^2) := by
        have h1 := (abs_le.mp hB).1
        calc d^2 * B ≥ d^2 * (-49) := mul_le_mul_of_nonneg_left h1 (sq_nonneg d)
          _ = -(49 * d^2) := by ring
      have hs2 : H * s^2 / 2 ≥ (70 * C + 49 + 1) * d^2 := by
        have hsq : (c0 * d)^2 ≤ s^2 := by
          have hc0d : 0 ≤ c0 * d := mul_nonneg hc0.le hdpos.le
          nlinarith [hs_ge, hc0d, sq_nonneg (s - c0 * d)]
        have h1 : H * (c0 * d)^2 / 2 ≤ H * s^2 / 2 := by gcongr
        have h2 : (70 * C + 49 + 1) * d^2 ≤ H * (c0 * d)^2 / 2 := by
          have hH' : 2 * (70 * C + 49 + 1) / c0^2 ≤ H := hH
          have hc0sq : 0 < c0^2 := by positivity
          have hmul : 2 * (70 * C + 49 + 1) ≤ H * c0^2 := by
            have := (div_le_iff₀ hc0sq).mp hH'
            linarith
          calc (70 * C + 49 + 1) * d^2
              ≤ (H * c0^2 / 2) * d^2 := by
                have : (70 * C + 49 + 1) ≤ H * c0^2 / 2 := by linarith
                exact mul_le_mul_of_nonneg_right this (sq_nonneg d)
            _ = H * (c0 * d)^2 / 2 := by ring
        linarith
      have hmain2 : d^2 ≤ d * L + d^2 * B + H * s^2 / 2 := by linarith
      have hnum := hsum_term
      rw [hlin_sum] at hnum
      have hmul : H * d^2 ≤ Esum H Y - Esum H reference7 := by
        have h1 : H * d^2 ≤ H * (d * L + d^2 * B + H * s^2 / 2) :=
          mul_le_mul_of_nonneg_left hmain2 hHpos.le
        have h2 : H * (d * L + d^2 * B + H * s^2 / 2) =
            H * (d * L + d^2 * B) + H^2 * s^2 / 2 := by ring
        linarith
      calc d^2 = H * d^2 / H := by field_simp
        _ ≤ (Esum H Y - Esum H reference7) / H :=
            div_le_div_of_nonneg_right hmul hHpos.le
    have hEX : Energy (dot (designForce H)) X =
        Energy (dot (designForce H)) Y := (energy_shape_eq (designForce H) hYshape).symm
    rw [hEX]
    dsimp [d] at hEnergy ⊢
    linarith

end M566Work
end Sphere.Proofs
