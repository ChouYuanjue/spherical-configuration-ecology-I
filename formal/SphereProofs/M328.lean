import SphereTasks.Part3
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section

open scoped BigOperators

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M328Work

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

private def permIsom (σ : Equiv.Perm (Fin 3)) : O where
  toFun x := WithLp.toLp 2 fun i => x.ofLp (σ i)
  invFun x := WithLp.toLp 2 fun i => x.ofLp (σ.symm i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (fun i => x.ofLp (σ i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
      simpa using Equiv.sum_comp σ (fun i => inner ℝ (x.ofLp i) (x.ofLp i))
    have hnorm : ‖WithLp.toLp 2 (fun i => x.ofLp (σ i))‖ = ‖x‖ := by
      nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (fun i => x.ofLp (σ i)))]
    exact hnorm

private lemma permIsom_apply (σ : Equiv.Perm (Fin 3)) (v : E) (k : Fin 3) :
    (permIsom σ v).ofLp k = v.ofLp (σ k) := rfl

private lemma affineFull_of_design2 {X : Points 8} (hd2 : Design2 X) : affineFull X := by
  intro b c hb
  have hc0 : c = 0 := by
    have hsum : ∑ i : Fin 8, inner ℝ (X i) b = ∑ _i : Fin 8, c := Finset.sum_congr rfl fun i _ => hb i
    rw [← sum_inner, hd2.1, inner_zero_left] at hsum
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    norm_num at hsum
    linarith only [hsum]
  subst hc0
  have hsq0 : ∑ i : Fin 8, inner ℝ (X i) b ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hb i, zero_pow (by norm_num)]
  have hnorm_sq : ∑ i : Fin 8, inner ℝ (X i) b ^ 2 = (8 / 3 : ℝ) * ‖b‖ ^ 2 := by
    have hexpand : ∀ i : Fin 8, inner ℝ (X i) b ^ 2 =
        ∑ p : Fin 3, ∑ q : Fin 3, b.ofLp p * b.ofLp q * ((X i).ofLp p * (X i).ofLp q) := by
      intro i
      have hi : inner ℝ (X i) b = ∑ p : Fin 3, b.ofLp p * (X i).ofLp p := by
        rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      rw [hi, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    calc ∑ p : Fin 3, ∑ i : Fin 8, ∑ q : Fin 3, b.ofLp p * b.ofLp q * ((X i).ofLp p * (X i).ofLp q)
        = ∑ p : Fin 3, ∑ q : Fin 3, b.ofLp p * b.ofLp q * ∑ i : Fin 8, (X i).ofLp p * (X i).ofLp q := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ p : Fin 3, ∑ q : Fin 3, b.ofLp p * b.ofLp q * (if p = q then (8 : ℝ) / 3 else 0) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [hd2.2 p q]
      _ = (8 / 3 : ℝ) * ∑ p : Fin 3, b.ofLp p * b.ofLp p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          fin_cases p <;> simp <;> ring
      _ = (8 / 3 : ℝ) * ‖b‖ ^ 2 := by
          congr 1
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial]
  have hb_norm : ‖b‖ ^ 2 = 0 := by linarith only [hsq0, hnorm_sq]
  have hb0 : ‖b‖ = 0 := mul_self_eq_zero.mp (by linear_combination hb_norm)
  exact ⟨norm_eq_zero.mp hb0, rfl⟩

end M328Work
open M328Work

theorem verifiedM328 (hM304 : M304) (hM305 : M305) : M328 := by
  intro X hcfg hd3 hndeg hnconst
  have hd2_iso : IsDesign2 X := ⟨hd3.1.1, fun a b => by simpa using hd3.1.2 a b⟩
  have haff : affineFull X := affineFull_of_design2 hd3.1
  obtain ⟨A, hA_lin, hA_spec⟩ := hM304 8 (Or.inr rfl) X hcfg.2 haff
  let j0 : Fin (9 - 8) := ⟨0, by norm_num⟩
  let M : Form3 := A j0
  have hM_ts : tracelessSym M := (hA_spec j0).1
  have hM_van : vanishesForm X M := (hA_spec j0).2.2 hd2_iso hd3.2
  have hM_ne : M ≠ 0 := hA_lin.ne_zero j0
  let T : E →ₗ[ℝ] E :=
    { toFun := qact M
      map_add' := fun x y => by
        ext i; simp only [qact, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext i; simp only [qact, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hT_sym : T.IsSymmetric := by
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, qact, RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hM_ts.1 i j]; ring
  have hn3 : Module.finrank ℝ E = 3 := by simp
  let b0 := hT_sym.eigenvectorBasis hn3
  let lam := hT_sym.eigenvalues hn3
  let Q0 : O := b0.repr
  have hQ0_self : ∀ v : E, ∀ k : Fin 3, (Q0 (T v)).ofLp k = lam k * (Q0 v).ofLp k :=
    fun v k => by simpa [Q0, b0, lam] using hT_sym.eigenvectorBasis_apply_self_apply hn3 v k
  have hQ0_basis : ∀ k m : Fin 3, (Q0 (b0 k)).ofLp m = if m = k then 1 else 0 := by
    intro k m
    rw [show (Q0 (b0 k)).ofLp m = inner ℝ (b0 m) (b0 k) from b0.repr_apply_apply (b0 k) m]
    exact (orthonormal_iff_ite.mp b0.orthonormal) m k
  have htrace : lam 0 + lam 1 + lam 2 = 0 := by
    have hlam_inner : ∀ k : Fin 3, lam k = inner ℝ (b0 k) (T (b0 k)) := by
      intro k
      calc lam k = ∑ m : Fin 3, (if m = k then (1 : ℝ) else 0) * (lam m * (if m = k then 1 else 0)) := by
            fin_cases k <;> simp
        _ = ∑ m : Fin 3, (Q0 (b0 k)).ofLp m * (Q0 (T (b0 k))).ofLp m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hQ0_self (b0 k) m, hQ0_basis k m]
        _ = inner ℝ (Q0 (b0 k)) (Q0 (T (b0 k))) := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [RCLike.inner_apply, conj_trivial, mul_comm]
        _ = inner ℝ (b0 k) (T (b0 k)) := Q0.inner_map_map (b0 k) (T (b0 k))
    have hsum_k : ∑ k : Fin 3, lam k =
        ∑ p : Fin 3, ∑ q : Fin 3, M p q * ∑ k : Fin 3, (b0 k).ofLp p * (b0 k).ofLp q := by
      simp_rw [hlam_inner]
      have hterm : ∀ k : Fin 3, inner ℝ (b0 k) (T (b0 k)) =
          ∑ p : Fin 3, ∑ q : Fin 3, M p q * ((b0 k).ofLp p * (b0 k).ofLp q) := by
        intro k
        rw [PiLp.inner_apply]
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, qact, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]
    have hb_parseval : ∀ p q : Fin 3, ∑ k : Fin 3, (b0 k).ofLp p * (b0 k).ofLp q =
        if p = q then 1 else 0 := by
      intro p q
      have hcoord : ∀ r k : Fin 3, (b0 k).ofLp r = (Q0 (stdBasis r)).ofLp k := by
        intro r k
        rw [← inner_stdBasis (b0 k) r, b0.repr_apply_apply (stdBasis r) k]
      simp_rw [hcoord]
      have hinner : ∑ k : Fin 3, (Q0 (stdBasis p)).ofLp k * (Q0 (stdBasis q)).ofLp k =
          inner ℝ (Q0 (stdBasis p)) (Q0 (stdBasis q)) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hinner, Q0.inner_map_map, PiLp.inner_apply]
      fin_cases p <;> fin_cases q <;> simp [stdBasis, RCLike.inner_apply]
    rw [← Fin.sum_univ_three lam, hsum_k]
    simp_rw [hb_parseval]
    have hdiag : ∀ p : Fin 3, (∑ q : Fin 3, M p q * (if p = q then (1 : ℝ) else 0)) = M p p := by
      intro p; fin_cases p <;> simp
    simp_rw [hdiag]
    exact hM_ts.2
  have hlam_ne : ∀ k : Fin 3, lam k ≠ 0 := by
    intro k hk
    apply hndeg
    refine ⟨M, hM_ts, hM_ne, hM_van, b0 k, ?_, ?_⟩
    · have hn : ‖b0 k‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, (orthonormal_iff_ite.mp b0.orthonormal) k k]
        simp
      intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hn; norm_num at hn
    · have hQT : Q0 (T (b0 k)) = 0 := by
        ext m
        rw [hQ0_self (b0 k) m, hQ0_basis k m]
        by_cases hm : m = k
        · subst hm; simp [hk]
        · simp [hm]
      have hTv : T (b0 k) = 0 := Q0.injective (by rw [hQT, map_zero])
      exact hTv
  have hY_quad0 : ∀ i : Fin 8,
      lam 0 * (Q0 (X i)).ofLp 0 ^ 2 + lam 1 * (Q0 (X i)).ofLp 1 ^ 2 + lam 2 * (Q0 (X i)).ofLp 2 ^ 2 = 0 := by
    intro i
    have hvi : inner ℝ (X i) (T (X i)) = 0 := hM_van i
    rw [← Q0.inner_map_map (X i) (T (X i)), PiLp.inner_apply, Fin.sum_univ_three] at hvi
    simp only [RCLike.inner_apply, conj_trivial, hQ0_self] at hvi
    linarith only [hvi]
  have hsign : ∃ (σ : Equiv.Perm (Fin 3)) (α β : ℝ), 0 < α ∧ 0 < β ∧
      (∀ i : Fin 8, α * (permIsom σ (Q0 (X i))).ofLp 0 ^ 2 + β * (permIsom σ (Q0 (X i))).ofLp 1 ^ 2 -
        (α + β) * (permIsom σ (Q0 (X i))).ofLp 2 ^ 2 = 0) := by
    simp only [permIsom_apply]
    rcases lt_or_gt_of_ne (hlam_ne 0) with h0 | h0 <;>
      rcases lt_or_gt_of_ne (hlam_ne 1) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hlam_ne 2) with h2 | h2
    · linarith only [htrace, h0, h1, h2]
    · refine ⟨Equiv.refl _, -lam 0, -lam 1, by linarith, by linarith, fun i => ?_⟩
      change -lam 0 * (Q0 (X i)).ofLp 0 ^ 2 + -lam 1 * (Q0 (X i)).ofLp 1 ^ 2 -
        (-lam 0 + -lam 1) * (Q0 (X i)).ofLp 2 ^ 2 = 0
      have hq := hY_quad0 i
      rw [show lam 2 = -(lam 0 + lam 1) by linarith only [htrace]] at hq
      linarith only [hq]
    · refine ⟨Equiv.swap 1 2, -lam 0, -lam 2, by linarith, by linarith, fun i => ?_⟩
      change -lam 0 * (Q0 (X i)).ofLp 0 ^ 2 + -lam 2 * (Q0 (X i)).ofLp 2 ^ 2 -
        (-lam 0 + -lam 2) * (Q0 (X i)).ofLp 1 ^ 2 = 0
      have hq := hY_quad0 i
      rw [show lam 1 = -(lam 0 + lam 2) by linarith only [htrace]] at hq
      linarith only [hq]
    · refine ⟨Equiv.swap 0 2, lam 2, lam 1, h2, h1, fun i => ?_⟩
      change lam 2 * (Q0 (X i)).ofLp 2 ^ 2 + lam 1 * (Q0 (X i)).ofLp 1 ^ 2 -
        (lam 2 + lam 1) * (Q0 (X i)).ofLp 0 ^ 2 = 0
      have hq := hY_quad0 i
      rw [show lam 0 = -(lam 1 + lam 2) by linarith only [htrace]] at hq
      linarith only [hq]
    · refine ⟨Equiv.swap 0 2, -lam 2, -lam 1, by linarith, by linarith, fun i => ?_⟩
      change -lam 2 * (Q0 (X i)).ofLp 2 ^ 2 + -lam 1 * (Q0 (X i)).ofLp 1 ^ 2 -
        (-lam 2 + -lam 1) * (Q0 (X i)).ofLp 0 ^ 2 = 0
      have hq := hY_quad0 i
      rw [show lam 0 = -(lam 1 + lam 2) by linarith only [htrace]] at hq
      linarith only [hq]
    · refine ⟨Equiv.swap 1 2, lam 0, lam 2, h0, h2, fun i => ?_⟩
      change lam 0 * (Q0 (X i)).ofLp 0 ^ 2 + lam 2 * (Q0 (X i)).ofLp 2 ^ 2 -
        (lam 0 + lam 2) * (Q0 (X i)).ofLp 1 ^ 2 = 0
      have hq := hY_quad0 i
      rw [show lam 1 = -(lam 0 + lam 2) by linarith only [htrace]] at hq
      linarith only [hq]
    · refine ⟨Equiv.refl _, lam 0, lam 1, h0, h1, fun i => ?_⟩
      change lam 0 * (Q0 (X i)).ofLp 0 ^ 2 + lam 1 * (Q0 (X i)).ofLp 1 ^ 2 -
        (lam 0 + lam 1) * (Q0 (X i)).ofLp 2 ^ 2 = 0
      have hq := hY_quad0 i
      rw [show lam 2 = -(lam 0 + lam 1) by linarith only [htrace]] at hq
      linarith only [hq]
    · linarith only [htrace, h0, h1, h2]
  obtain ⟨σ, α, β, hα, hβ, hY_eq⟩ := hsign
  let Q : O := Q0.trans (permIsom σ)
  let Y : Points 8 := fun i => Q (X i)
  have hY_norm : ∀ i : Fin 8, (Y i).ofLp 0 ^ 2 + (Y i).ofLp 1 ^ 2 + (Y i).ofLp 2 ^ 2 = 1 := by
    intro i
    have hn : ‖Y i‖ ^ 2 = 1 := by simp [Y, Q.norm_map, hcfg.2 i]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at hn
    simp only [RCLike.inner_apply, conj_trivial] at hn
    linarith only [hn, show (Y i).ofLp 0 * (Y i).ofLp 0 = (Y i).ofLp 0 ^ 2 by ring,
      show (Y i).ofLp 1 * (Y i).ofLp 1 = (Y i).ofLp 1 ^ 2 by ring,
      show (Y i).ofLp 2 * (Y i).ofLp 2 = (Y i).ofLp 2 ^ 2 by ring]
  have hαβ : α ≠ β := by
    intro h
    apply hnconst
    refine ⟨Q.symm (stdBasis 2), by simpa [Q.symm.norm_map] using norm_stdBasis 2, fun i => ?_⟩
    have hin : inner ℝ (X i) (Q.symm (stdBasis 2)) = (Y i).ofLp 2 := by
      calc inner ℝ (X i) (Q.symm (stdBasis 2))
          = inner ℝ (Q.symm (Y i)) (Q.symm (stdBasis 2)) := by simp [Y]
        _ = inner ℝ (Y i) (stdBasis 2) := Q.symm.inner_map_map (Y i) (stdBasis 2)
        _ = (Y i).ofLp 2 := inner_stdBasis (Y i) 2
    rw [hin]
    have heqi : α * (Y i).ofLp 0 ^ 2 + β * (Y i).ofLp 1 ^ 2 - (α + β) * (Y i).ofLp 2 ^ 2 = 0 :=
      hY_eq i
    have hni := hY_norm i
    rw [h] at heqi
    nlinarith [hβ]
  let a : ℝ := √((α + β) / α)
  let b : ℝ := √((α + β) / β)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos (by linarith) hα)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos (by linarith) hβ)
  have ha_sq : a ^ 2 = (α + β) / α := Real.sq_sqrt (div_pos (by linarith) hα).le
  have hb_sq : b ^ 2 = (α + β) / β := Real.sq_sqrt (div_pos (by linarith) hβ).le
  have hab_ne : a ≠ b := by
    intro h
    have hsq : (α + β) / α = (α + β) / β := by rw [← ha_sq, ← hb_sq, h]
    field_simp [hα.ne', hβ.ne'] at hsq
    exact hαβ hsq.symm
  have hab_inv : 1 / a ^ 2 + 1 / b ^ 2 = 1 := by
    rw [ha_sq, hb_sq]
    field_simp [hα.ne', hβ.ne', (by linarith : α + β ≠ 0)]
  have hYt_ne : ∀ i : Fin 8, (Y i).ofLp 2 ≠ 0 := by
    intro i ht
    have heqi : α * (Y i).ofLp 0 ^ 2 + β * (Y i).ofLp 1 ^ 2 - (α + β) * (Y i).ofLp 2 ^ 2 = 0 :=
      hY_eq i
    rw [ht, zero_pow (by norm_num), mul_zero, sub_zero] at heqi
    have hx0 : (Y i).ofLp 0 = 0 := by
      have hxsq : (Y i).ofLp 0 ^ 2 = 0 := by
        nlinarith [sq_nonneg ((Y i).ofLp 0), sq_nonneg ((Y i).ofLp 1), hα, hβ]
      exact mul_self_eq_zero.mp (by linear_combination hxsq)
    have hy0 : (Y i).ofLp 1 = 0 := by
      have hysq : (Y i).ofLp 1 ^ 2 = 0 := by
        nlinarith [sq_nonneg ((Y i).ofLp 0), sq_nonneg ((Y i).ofLp 1), hα, hβ]
      exact mul_self_eq_zero.mp (by linear_combination hysq)
    have hn := hY_norm i
    rw [hx0, hy0, ht] at hn
    norm_num at hn
  let z : Fin 8 → ℂ := fun i =>
    ⟨(Y i).ofLp 0 / (a * (Y i).ofLp 2), (Y i).ofLp 1 / (b * (Y i).ofLp 2)⟩
  have hz_norm : ∀ i : Fin 8, ‖z i‖ = 1 := by
    intro i
    have hnsq : ‖z i‖ ^ 2 = 1 := by
      have hns : ‖z i‖ ^ 2 = (z i).re ^ 2 + (z i).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply, sq]
      rw [hns]
      dsimp [z]
      have ht := hYt_ne i
      have heqY : α * (Y i).ofLp 0 ^ 2 + β * (Y i).ofLp 1 ^ 2 - (α + β) * (Y i).ofLp 2 ^ 2 = 0 :=
        hY_eq i
      have heqi : α * (Y i).ofLp 0 ^ 2 + β * (Y i).ofLp 1 ^ 2 = (α + β) * (Y i).ofLp 2 ^ 2 := by
        linarith only [heqY]
      rw [div_pow, div_pow, mul_pow, mul_pow, ha_sq, hb_sq]
      field_simp [hα.ne', hβ.ne', ht, (by linarith : α + β ≠ 0)]
      nlinarith [heqi]
    nlinarith [norm_nonneg (z i)]
  have hz_inj : Function.Injective z := by
    intro i j hij
    have hre : (Y i).ofLp 0 / (a * (Y i).ofLp 2) = (Y j).ofLp 0 / (a * (Y j).ofLp 2) :=
      congrArg Complex.re hij
    have him : (Y i).ofLp 1 / (b * (Y i).ofLp 2) = (Y j).ofLp 1 / (b * (Y j).ofLp 2) :=
      congrArg Complex.im hij
    have h0 : (Y j).ofLp 2 * (Y i).ofLp 0 = (Y i).ofLp 2 * (Y j).ofLp 0 := by
      have := hre
      field_simp [ha_pos.ne', hYt_ne i, hYt_ne j] at this
      linarith only [this]
    have h1 : (Y j).ofLp 2 * (Y i).ofLp 1 = (Y i).ofLp 2 * (Y j).ofLp 1 := by
      have := him
      field_simp [hb_pos.ne', hYt_ne i, hYt_ne j] at this
      linarith only [this]
    have hsmul : (Y j).ofLp 2 • Y i = (Y i).ofLp 2 • Y j := by
      ext k
      fin_cases k
      · exact h0
      · exact h1
      · simp only [Fin.isValue]
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
        rfl
    have hnorm_eq : |(Y j).ofLp 2| = |(Y i).ofLp 2| := by
      have hL : ‖(Y j).ofLp 2 • Y i‖ = |(Y j).ofLp 2| := by
        rw [norm_smul, Real.norm_eq_abs, show ‖Y i‖ = 1 from by simp [Y, Q.norm_map, hcfg.2 i], mul_one]
      have hR : ‖(Y i).ofLp 2 • Y j‖ = |(Y i).ofLp 2| := by
        rw [norm_smul, Real.norm_eq_abs, show ‖Y j‖ = 1 from by simp [Y, Q.norm_map, hcfg.2 j], mul_one]
      rw [← hL, ← hR, hsmul]
    have hts : (Y i).ofLp 2 = (Y j).ofLp 2 ∨ (Y i).ofLp 2 = -(Y j).ofLp 2 :=
      abs_eq_abs.mp hnorm_eq.symm
    rcases hts with heq | hneg
    · have hYeq : Y i = Y j := by
        ext k
        have hk := congrArg (fun w : E => w.ofLp k) hsmul
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← heq] at hk
        exact mul_left_cancel₀ (hYt_ne i) hk
      exact hcfg.1 (Q.injective hYeq)
    · have hYneg : Y i = -Y j := by
        ext k
        have hk := congrArg (fun w : E => w.ofLp k) hsmul
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hneg] at hk
        simp only [PiLp.neg_apply]
        have hk2 : (-(Y j).ofLp 2) * (Y i).ofLp k = (-(Y j).ofLp 2) * (-(Y j).ofLp k) := by
          linarith only [hk]
        exact mul_left_cancel₀ (neg_ne_zero.mpr (hYt_ne j)) hk2
      have hXneg : X i = -X j := Q.injective (by simpa [Y, map_neg] using hYneg)
      by_contra hne
      exact hndeg (hM305 8 (Or.inr rfl) X hcfg.2 hd2_iso hd3.2 (Or.inr ⟨i, j, hne, Or.inr hXneg⟩))
  refine ⟨Q, a, b, z, ha_pos, hb_pos, hab_ne, hab_inv, hz_inj, fun i => ⟨hz_norm i, hYt_ne i, ?_, ?_⟩⟩
  · change (Y i).ofLp 0 = a * (z i).re * (Y i).ofLp 2
    dsimp [z]
    field_simp [ha_pos.ne', hYt_ne i]
  · change (Y i).ofLp 1 = b * (z i).im * (Y i).ofLp 2
    dsimp [z]
    field_simp [hb_pos.ne', hYt_ne i]

end Sphere.Proofs
