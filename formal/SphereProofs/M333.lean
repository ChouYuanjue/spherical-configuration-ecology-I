import SphereTasks.Part3

noncomputable section

open scoped BigOperators

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M333Work

private def stdBasis (k : Fin 3) : E :=
  WithLp.toLp 2 fun j : Fin 3 => if j = k then (1 : ℝ) else 0

private lemma inner_stdBasis (x : E) (k : Fin 3) : inner ℝ x (stdBasis k) = x.ofLp k := by
  rw [PiLp.inner_apply]
  fin_cases k <;> simp [stdBasis]

private lemma norm_stdBasis (k : Fin 3) : ‖stdBasis k‖ = 1 := by
  have hsq : ‖stdBasis k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_stdBasis]
    fin_cases k <;> simp [stdBasis]
  nlinarith [norm_nonneg (stdBasis k)]

private lemma design3_of_orth {X : Points 8} (Q : O) (hd3 : Design3 X) :
    Design3 (fun i => Q (X i)) := by
  have hexpand : ∀ (u : E) (x : E), inner ℝ x u = ∑ p : Fin 3, u.ofLp p * x.ofLp p := by
    intro u x
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc ∑ i : Fin 8, Q (X i) = Q (∑ i : Fin 8, X i) := (map_sum Q _ _).symm
      _ = Q 0 := by rw [hd3.1.1]
      _ = 0 := Q.map_zero
  · intro a b
    let u := Q.symm (stdBasis a)
    let v := Q.symm (stdBasis b)
    have hterm : ∀ i : Fin 8, (Q (X i)).ofLp a * (Q (X i)).ofLp b =
        ∑ p : Fin 3, ∑ q : Fin 3, u.ofLp p * v.ofLp q * ((X i).ofLp p * (X i).ofLp q) := by
      intro i
      have ha : (Q (X i)).ofLp a = inner ℝ (X i) u := by
        rw [← inner_stdBasis (Q (X i)) a]
        simpa [u] using (Q.symm.inner_map_map (Q (X i)) (stdBasis a)).symm
      have hb : (Q (X i)).ofLp b = inner ℝ (X i) v := by
        rw [← inner_stdBasis (Q (X i)) b]
        simpa [v] using (Q.symm.inner_map_map (Q (X i)) (stdBasis b)).symm
      rw [ha, hb, hexpand u (X i), hexpand v (X i), Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc ∑ p : Fin 3, ∑ i : Fin 8, ∑ q : Fin 3,
          u.ofLp p * v.ofLp q * ((X i).ofLp p * (X i).ofLp q)
        = ∑ p : Fin 3, ∑ q : Fin 3,
            u.ofLp p * v.ofLp q * (∑ i : Fin 8, (X i).ofLp p * (X i).ofLp q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ p : Fin 3, ∑ q : Fin 3,
            u.ofLp p * v.ofLp q * (if p = q then (8 : ℝ) / 3 else 0) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [hd3.1.2 p q]
      _ = (8 / 3 : ℝ) * ∑ p : Fin 3, u.ofLp p * v.ofLp p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          fin_cases p <;> simp <;> ring
      _ = (8 / 3 : ℝ) * inner ℝ u v := by
          congr 1
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
      _ = (8 / 3 : ℝ) * inner ℝ (stdBasis a) (stdBasis b) := by
          congr 1
          exact Q.symm.inner_map_map (stdBasis a) (stdBasis b)
      _ = if a = b then 8 / 3 else 0 := by
          rw [PiLp.inner_apply]
          fin_cases a <;> fin_cases b <;>
            simp [stdBasis, RCLike.inner_apply]
  · intro a b c
    let u := Q.symm (stdBasis a)
    let v := Q.symm (stdBasis b)
    let w := Q.symm (stdBasis c)
    have hterm : ∀ i : Fin 8, (Q (X i)).ofLp a * (Q (X i)).ofLp b * (Q (X i)).ofLp c =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          u.ofLp p * v.ofLp q * w.ofLp r * ((X i).ofLp p * (X i).ofLp q * (X i).ofLp r) := by
      intro i
      have ha : (Q (X i)).ofLp a = inner ℝ (X i) u := by
        rw [← inner_stdBasis (Q (X i)) a]
        simpa [u] using (Q.symm.inner_map_map (Q (X i)) (stdBasis a)).symm
      have hb : (Q (X i)).ofLp b = inner ℝ (X i) v := by
        rw [← inner_stdBasis (Q (X i)) b]
        simpa [v] using (Q.symm.inner_map_map (Q (X i)) (stdBasis b)).symm
      have hc : (Q (X i)).ofLp c = inner ℝ (X i) w := by
        rw [← inner_stdBasis (Q (X i)) c]
        simpa [w] using (Q.symm.inner_map_map (Q (X i)) (stdBasis c)).symm
      rw [ha, hb, hc, hexpand u (X i), hexpand v (X i), hexpand w (X i)]
      calc (∑ p : Fin 3, u.ofLp p * (X i).ofLp p) * (∑ q : Fin 3, v.ofLp q * (X i).ofLp q) *
            (∑ r : Fin 3, w.ofLp r * (X i).ofLp r)
          = (∑ p : Fin 3, ∑ q : Fin 3, u.ofLp p * v.ofLp q * ((X i).ofLp p * (X i).ofLp q)) *
              (∑ r : Fin 3, w.ofLp r * (X i).ofLp r) := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
              u.ofLp p * v.ofLp q * w.ofLp r * ((X i).ofLp p * (X i).ofLp q * (X i).ofLp r) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.mul_sum, hd3.2 p q r, mul_zero]

private lemma orth_map_unit_to_z (e : E) (he : ‖e‖ = 1) : ∃ Q : O, Q e = stdBasis 2 := by
  let e2 := stdBasis 2
  by_cases h : e = e2
  · exact ⟨LinearIsometryEquiv.refl ℝ E, h⟩
  · let d := e - e2
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr h
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let u := (‖d‖⁻¹) • d
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    have hu_sq : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let R : O :=
      { toFun := fun x => x - (2 * inner ℝ x u) • u
        invFun := fun x => x - (2 * inner ℝ x u) • u
        left_inv := fun x => by
          dsimp only
          have hin : inner ℝ (x - (2 * inner ℝ x u) • u) u = -inner ℝ x u := by
            rw [inner_sub_left, real_inner_smul_left, hu_sq]
            ring
          rw [hin]
          simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
        right_inv := fun x => by
          dsimp only
          have hin : inner ℝ (x - (2 * inner ℝ x u) • u) u = -inner ℝ x u := by
            rw [inner_sub_left, real_inner_smul_left, hu_sq]
            ring
          rw [hin]
          simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
        map_add' := fun x y => by
          rw [inner_add_left]
          simp only [mul_add, add_smul]
          abel
        map_smul' := fun r x => by
          rw [real_inner_smul_left]
          simp only [RingHom.id_apply, smul_sub, smul_smul]
          congr 2; ring
        norm_map' := fun x => by
          let c : ℝ := 2 * inner ℝ x u
          have h1 : inner ℝ (c • u) (c • u) = c ^ 2 := by
            rw [real_inner_smul_left, real_inner_smul_right, hu_sq]
            ring
          have h2 : inner ℝ x (c • u) = c * inner ℝ x u := real_inner_smul_right x u c
          have h3 : inner ℝ (c • u) x = c * inner ℝ x u := by
            rw [real_inner_comm]
            exact h2
          have hsq : ‖x - c • u‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
            dsimp [c]
            ring
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    refine ⟨R, ?_⟩
    have hd_sq : ‖d‖ ^ 2 = 2 * inner ℝ e d := by
      have he2 : ‖e2‖ = 1 := norm_stdBasis 2
      have h1 : ‖d‖ ^ 2 = inner ℝ e e - 2 * inner ℝ e e2 + inner ℝ e2 e2 := by
        dsimp [d]
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm e2 e]
        ring
      have h2 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
      have h3 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq, he2, one_pow]
      have h4 : inner ℝ e d = inner ℝ e e - inner ℝ e e2 := by dsimp [d]; rw [inner_sub_right]
      linarith only [h1, h2, h3, h4]
    have hcoeff : 2 * inner ℝ e u = ‖d‖ := by
      dsimp [u]
      rw [real_inner_smul_right]
      have : 2 * (‖d‖⁻¹ * inner ℝ e d) = ‖d‖⁻¹ * (2 * inner ℝ e d) := by ring
      rw [this, ← hd_sq, sq, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    calc R e = e - (2 * inner ℝ e u) • u := rfl
      _ = e - ‖d‖ • ((‖d‖⁻¹) • d) := by rw [hcoeff]
      _ = e - d := by rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      _ = e2 := sub_sub_cancel e e2

end M333Work
open M333Work

theorem verifiedM333 (hM326 : M326) (hM327 : M327) (hM328 : M328)
    (hM330 : M330) (hM331 : M331) (hM332 : M332) : M333 := by
  intro X hcfg
  constructor
  · intro hd3
    have hch : constantHeight X := by
      by_cases hdeg : degenerateForm X
      · exact hM327 X hcfg hd3 hdeg
      · by_contra hnch
        rcases hM328 X hcfg hd3 hdeg hnch with ⟨Q0, a, b, z, hconic⟩
        let Y0 : Points 8 := fun i => Q0 (X i)
        have hcfgY0 : Configuration Y0 :=
          ⟨fun i j hij => hcfg.1 (Q0.injective hij), fun i => by
            dsimp [Y0]
            rw [Q0.norm_map, hcfg.2 i]⟩
        have hd3Y0 : Design3 Y0 := design3_of_orth Q0 hd3
        have hpres : Preserves Y0 (halfTurn (xyz 0 0 1)) :=
          hM330 Y0 a b z hcfgY0 hd3Y0 hconic
        rcases hM331 Y0 a b z hcfgY0 hd3Y0 hconic hpres with ⟨e, he, hinner⟩
        refine hnch ⟨Q0.symm e, ?_, fun i => ?_⟩
        · rw [Q0.symm.norm_map, he]
        · calc inner ℝ (X i) (Q0.symm e) ^ 2
              = inner ℝ (Q0 (X i)) (Q0 (Q0.symm e)) ^ 2 := by rw [Q0.inner_map_map]
            _ = inner ℝ (Y0 i) e ^ 2 := by rw [Q0.apply_symm_apply]
            _ = 1 / 3 := hinner i
    rcases hch with ⟨e, he, hinner⟩
    rcases orth_map_unit_to_z e he with ⟨Q, hQe⟩
    let Y : Points 8 := fun i => Q (X i)
    have hcfgY : Configuration Y :=
      ⟨fun i j hij => hcfg.1 (Q.injective hij), fun i => by
        dsimp [Y]
        rw [Q.norm_map, hcfg.2 i]⟩
    have hd3Y : Design3 Y := design3_of_orth Q hd3
    have hh0 : (0 : ℝ) < 1 / 3 := by norm_num
    have hh1 : (1 : ℝ) / 3 < 1 := by norm_num
    have hzY : ∀ i : Fin 8, Y i 2 ^ 2 = 1 / 3 := by
      intro i
      have h2 : Y i 2 = inner ℝ (X i) e := by
        calc Y i 2 = inner ℝ (Y i) (stdBasis 2) := (inner_stdBasis (Y i) 2).symm
          _ = inner ℝ (Q (X i)) (Q e) := by dsimp [Y]; rw [hQe]
          _ = inner ℝ (X i) e := Q.inner_map_map (X i) e
      rw [h2, hinner i]
    have hxy : (∑ i : Fin 8, Y i 0 ^ 2) = ∑ i : Fin 8, Y i 1 ^ 2 := by
      have h0 : ∑ i : Fin 8, Y i 0 ^ 2 = (8 : ℝ) / 3 := by
        have h00 := hd3Y.1.2 0 0
        simp only [↓reduceIte] at h00
        simpa only [sq] using h00
      have h1 : ∑ i : Fin 8, Y i 1 ^ 2 = (8 : ℝ) / 3 := by
        have h11 := hd3Y.1.2 1 1
        simp only [↓reduceIte] at h11
        simpa only [sq] using h11
      rw [h0, h1]
    rcases hM326 Y (1 / 3) hcfgY hh0 hh1 hd3Y.1.1 hd3Y.2 hzY
        (fun a b hab => by simpa [hab] using hd3Y.1.2 a b) hxy with
      ⟨θ, hθ0, hθpi, hshape⟩
    rcases (shape_eq_iff Y (squarePair (1 / 3) θ)).mp hshape with ⟨Q1, σ, hQ1⟩
    refine ⟨Q.trans Q1.symm, θ, hθ0, hθpi, ?_⟩
    have hrange :
        Set.range (fun i => (Q.trans Q1.symm) (X i)) = Set.range (squarePair (1 / 3) θ) := by
      ext p
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨σ i, ?_⟩
        change squarePair (1 / 3) θ (σ i) = Q1.symm (Y i)
        rw [hQ1 i, Q1.symm_apply_apply]
      · rintro ⟨j, rfl⟩
        refine ⟨σ.symm j, ?_⟩
        change Q1.symm (Y (σ.symm j)) = squarePair (1 / 3) θ j
        rw [hQ1 (σ.symm j), Q1.symm_apply_apply, Equiv.apply_symm_apply]
    rw [hrange]
    ext p
    have hsq_val : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    have hsq23 : Real.sqrt (1 - Real.sqrt (1 / 3) ^ 2) = Real.sqrt (2 / 3) := by
      rw [hsq_val]
      norm_num
    have hsqn23 : Real.sqrt (1 - (-Real.sqrt (1 / 3)) ^ 2) = Real.sqrt (2 / 3) := by
      rw [neg_sq, hsq_val]
      norm_num
    have hinv3 : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < 4
      · refine ⟨⟨i.val, hi⟩, 1, Or.inl rfl, ?_⟩
        simp only [squarePair, hi, ↓reduceIte, polar]
        rw [hsq23, hinv3, add_zero]
      · have hge : 4 ≤ i.val := Nat.le_of_not_lt hi
        have hjlt : i.val - 4 < 4 := by omega
        refine ⟨⟨i.val - 4, hjlt⟩, -1, Or.inr rfl, ?_⟩
        have hcast : ((i.val - 4 : ℕ) : ℝ) = (i.val : ℝ) - 4 := Nat.cast_sub hge
        have ha :
            ((i.val : ℝ) - 4) * (Real.pi / 2) + θ =
              ((⟨i.val - 4, hjlt⟩ : Fin 4).val : ℝ) * (Real.pi / 2) +
                if (-1 : ℝ) = 1 then 0 else θ := by
          have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [hne, hcast]
        have hneg : -(1 / Real.sqrt 3) = (-1 : ℝ) / Real.sqrt 3 := by ring
        simp only [squarePair, hi, ↓reduceIte, polar]
        rw [hsqn23, hinv3, ha, hneg]
    · rintro ⟨j, s, hs, hp⟩
      rcases hs with rfl | rfl
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        have hlt : (⟨j.val, by omega⟩ : Fin 8).val < 4 := j.isLt
        rw [hp]
        simp only [squarePair, hlt, ↓reduceIte, polar]
        rw [hsq23, hinv3, add_zero]
      · refine ⟨⟨j.val + 4, by omega⟩, ?_⟩
        have hnlt : ¬(⟨j.val + 4, by omega⟩ : Fin 8).val < 4 := by dsimp; omega
        have ha :
            (((⟨j.val + 4, by omega⟩ : Fin 8).val : ℝ) - 4) * (Real.pi / 2) + θ =
              (j.val : ℝ) * (Real.pi / 2) + if (-1 : ℝ) = 1 then 0 else θ := by
          have hne : (-1 : ℝ) ≠ 1 := by norm_num
          dsimp
          push_cast
          simp [hne]
        have hneg : -(1 / Real.sqrt 3) = (-1 : ℝ) / Real.sqrt 3 := by ring
        rw [hp]
        simp only [squarePair, hnlt, ↓reduceIte, polar]
        rw [hsqn23, hinv3, ha, hneg]
  · intro hs
    exact (hM332 X hcfg hs).1

end Sphere.Proofs
