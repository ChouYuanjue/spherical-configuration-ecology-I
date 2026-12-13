import SphereTasks.Part3

noncomputable section

open scoped BigOperators

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M327Work

private lemma eq_zero_of_cube_eq_zero {r : ℝ} (h : r ^ 3 = 0) : r = 0 := by
  have h1 : r * (r * r) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with hr | h2
  · exact hr
  · exact mul_self_eq_zero.mp h2

private lemma eq_zero_of_sq_eq_zero {r : ℝ} (h : r ^ 2 = 0) : r = 0 :=
  mul_self_eq_zero.mp (by linear_combination h)

private lemma ordered_four_height_sq {u0 u1 u2 u3 v0 v1 v2 v3 : ℝ}
    (hu01 : u1 = -u0) (hu23 : u3 = -u2)
    (hsq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 8 / 3)
    (hxz : u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3 = 0)
    (hx2z : u0 ^ 2 * v0 + u1 ^ 2 * v1 + u2 ^ 2 * v2 + u3 ^ 2 * v3 = 0)
    (hn0 : u0 ^ 2 + v0 ^ 2 = 1) (hn1 : u1 ^ 2 + v1 ^ 2 = 1)
    (hn2 : u2 ^ 2 + v2 ^ 2 = 1) (hn3 : u3 ^ 2 + v3 ^ 2 = 1) :
    v0 ^ 2 = 1 / 3 ∧ v1 ^ 2 = 1 / 3 ∧ v2 ^ 2 = 1 / 3 ∧ v3 ^ 2 = 1 / 3 := by
  let A : ℝ := u0 ^ 2
  let B : ℝ := u2 ^ 2
  have hu1 : u1 ^ 2 = A := by dsimp [A]; rw [hu01, neg_sq]
  have hu3 : u3 ^ 2 = B := by dsimp [B]; rw [hu23, neg_sq]
  have hAB : A + B = 4 / 3 := by dsimp [A, B] at hu1 hu3 ⊢; linarith
  have hB : B = 4 / 3 - A := by linarith
  have hv0_sq : v0 ^ 2 = 1 - A := by dsimp [A]; linarith
  have hv1_sq : v1 ^ 2 = 1 - A := by dsimp [A] at hu1 ⊢; linarith
  have hv2_sq : v2 ^ 2 = 1 - B := by dsimp [B]; linarith
  have hv3_sq : v3 ^ 2 = 1 - B := by dsimp [B] at hu3 ⊢; linarith
  have hv01 : v1 = v0 ∨ v1 = -v0 := by
    have hfac : (v1 - v0) * (v1 + v0) = 0 := by linarith [show (v1 - v0) * (v1 + v0) = v1 ^ 2 - v0 ^ 2 by ring]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hv23 : v3 = v2 ∨ v3 = -v2 := by
    have hfac : (v3 - v2) * (v3 + v2) = 0 := by linarith [show (v3 - v2) * (v3 + v2) = v3 ^ 2 - v2 ^ 2 by ring]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hA_val : A = 2 / 3 := by
    rcases hv01 with hv01 | hv01 <;> rcases hv23 with hv23 | hv23
    · have heq : A * v0 + B * v2 = 0 := by
        have h' := hx2z
        rw [hu1, hu3, hv01, hv23] at h'
        dsimp [A, B] at h' ⊢
        linarith
      have hsqeq : A ^ 2 * (1 - A) = B ^ 2 * (1 - B) := by
        calc A ^ 2 * (1 - A) = (A * v0) ^ 2 := by rw [← hv0_sq]; ring
          _ = (-B * v2) ^ 2 := by rw [show A * v0 = -B * v2 by linarith]
          _ = B ^ 2 * (1 - B) := by rw [← hv2_sq]; ring
      rw [hB] at hsqeq
      have hcub : -2 * (A - 2 / 3) ^ 3 = 0 := by
        calc -2 * (A - 2 / 3) ^ 3 = A ^ 2 * (1 - A) - (4 / 3 - A) ^ 2 * (1 - (4 / 3 - A)) := by ring
          _ = 0 := sub_eq_zero.mpr hsqeq
      have h3 : (A - 2 / 3) ^ 3 = 0 := by linarith only [hcub]
      exact sub_eq_zero.mp (eq_zero_of_cube_eq_zero h3)
    · have hB0 : B * (1 - B) = 0 := by
        have h2 : u2 * v2 = 0 := by rw [hu01, hu23, hv01, hv23] at hxz; linarith only [hxz]
        calc B * (1 - B) = (u2 * v2) ^ 2 := by dsimp [B]; rw [← hv2_sq]; ring
          _ = 0 := by rw [h2]; ring
      have hA0 : A ^ 2 * (1 - A) = 0 := by
        have h1 : A * v0 = 0 := by
          have h' := hx2z
          rw [hu1, hu3, hv01, hv23] at h'
          dsimp [A, B] at h' ⊢
          linarith only [h']
        calc A ^ 2 * (1 - A) = (A * v0) ^ 2 := by rw [← hv0_sq]; ring
          _ = 0 := by rw [h1]; ring
      rcases mul_eq_zero.mp hA0 with hA2 | hA1
      · have hA0' : A = 0 := eq_zero_of_sq_eq_zero hA2
        rcases mul_eq_zero.mp hB0 with hB0' | hB1
        · linarith only [hAB, hA0', hB0']
        · linarith only [hAB, hA0', hB1]
      · rcases mul_eq_zero.mp hB0 with hB0' | hB1
        · linarith only [hAB, hA1, hB0']
        · linarith only [hAB, hA1, hB1]
    · have hA0 : A * (1 - A) = 0 := by
        have h1 : u0 * v0 = 0 := by rw [hu01, hu23, hv01, hv23] at hxz; linarith only [hxz]
        calc A * (1 - A) = (u0 * v0) ^ 2 := by dsimp [A]; rw [← hv0_sq]; ring
          _ = 0 := by rw [h1]; ring
      have hB0 : B ^ 2 * (1 - B) = 0 := by
        have h2 : B * v2 = 0 := by
          have h' := hx2z
          rw [hu1, hu3, hv01, hv23] at h'
          dsimp [A, B] at h' ⊢
          linarith only [h']
        calc B ^ 2 * (1 - B) = (B * v2) ^ 2 := by rw [← hv2_sq]; ring
          _ = 0 := by rw [h2]; ring
      rcases mul_eq_zero.mp hA0 with hA0' | hA1
      · rcases mul_eq_zero.mp hB0 with hB2 | hB1
        · have hB0' : B = 0 := eq_zero_of_sq_eq_zero hB2; linarith only [hAB, hA0', hB0']
        · linarith only [hAB, hA0', hB1]
      · rcases mul_eq_zero.mp hB0 with hB2 | hB1
        · have hB0' : B = 0 := eq_zero_of_sq_eq_zero hB2; linarith only [hAB, hA1, hB0']
        · linarith only [hAB, hA1, hB1]
    · have heq : u0 * v0 + u2 * v2 = 0 := by rw [hu01, hu23, hv01, hv23] at hxz; linarith only [hxz]
      have hsqeq : A * (1 - A) = B * (1 - B) := by
        calc A * (1 - A) = (u0 * v0) ^ 2 := by dsimp [A]; rw [← hv0_sq]; ring
          _ = (-u2 * v2) ^ 2 := by rw [show u0 * v0 = -u2 * v2 by linarith only [heq]]
          _ = B * (1 - B) := by dsimp [B]; rw [← hv2_sq]; ring
      rw [hB] at hsqeq
      have hlin : -2 / 3 * (A - 2 / 3) = 0 := by
        calc -2 / 3 * (A - 2 / 3) = A * (1 - A) - (4 / 3 - A) * (1 - (4 / 3 - A)) := by ring
          _ = 0 := sub_eq_zero.mpr hsqeq
      linarith only [hlin]
  have hB_val : B = 2 / 3 := by linarith only [hAB, hA_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hv0_sq, hv1_sq, hv2_sq, hv3_sq, hA_val, hB_val]

private lemma four_point_height_sq (x z : Fin 4 → ℝ)
    (hsum : x 0 + x 1 + x 2 + x 3 = 0)
    (hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 8 / 3)
    (hcub : x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + x 3 ^ 3 = 0)
    (hxz : x 0 * z 0 + x 1 * z 1 + x 2 * z 2 + x 3 * z 3 = 0)
    (hx2z : x 0 ^ 2 * z 0 + x 1 ^ 2 * z 1 + x 2 ^ 2 * z 2 + x 3 ^ 2 * z 3 = 0)
    (hunit : ∀ k : Fin 4, x k ^ 2 + z k ^ 2 = 1) :
    ∀ k : Fin 4, z k ^ 2 = 1 / 3 := by
  have hx3 : x 3 = -(x 0 + x 1 + x 2) := by linarith
  have hfac : -3 * (x 0 + x 1) * (x 1 + x 2) * (x 2 + x 0) = 0 := by
    have hid : x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + (-(x 0 + x 1 + x 2)) ^ 3 =
        -3 * (x 0 + x 1) * (x 1 + x 2) * (x 2 + x 0) := by ring
    rw [← hid, ← hx3]
    exact hcub
  have hdisj : x 0 + x 1 = 0 ∨ x 1 + x 2 = 0 ∨ x 2 + x 0 = 0 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h11 | h12
      · rcases mul_eq_zero.mp h11 with hneg | h01
        · norm_num at hneg
        · exact Or.inl h01
      · exact Or.inr (Or.inl h12)
    · exact Or.inr (Or.inr h2)
  have hall : z 0 ^ 2 = 1 / 3 ∧ z 1 ^ 2 = 1 / 3 ∧ z 2 ^ 2 = 1 / 3 ∧ z 3 ^ 2 = 1 / 3 := by
    rcases hdisj with h01 | h12 | h20
    · exact ordered_four_height_sq (by linarith) (by linarith) hsq hxz hx2z
        (hunit 0) (hunit 1) (hunit 2) (hunit 3)
    · have hres := ordered_four_height_sq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (hunit 1) (hunit 2) (hunit 0) (hunit 3)
      exact ⟨hres.2.2.1, hres.1, hres.2.1, hres.2.2.2⟩
    · have hres := ordered_four_height_sq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (hunit 2) (hunit 0) (hunit 1) (hunit 3)
      exact ⟨hres.2.1, hres.2.2.1, hres.1, hres.2.2.2⟩
  intro k
  fin_cases k
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2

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
          refine Finset.sum_congr rfl fun p _ => by simp [mul_comm]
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

private lemma layer_z_sq (Y : Points 8) (hunit : UnitPoints Y) (hd3 : Design3 Y)
    (a b : Fin 3) (ha2 : a ≠ 2) (hb2 : b ≠ 2) (hab : a ≠ b)
    (S : Finset (Fin 8)) (hcard : S.card = 4)
    (hzb : ∀ i ∈ S, (Y i).ofLp b = 0)
    (hza : ∀ i ∉ S, (Y i).ofLp a = 0) :
    ∀ i ∈ S, (Y i).ofLp 2 ^ 2 = 1 / 3 := by
  have sum_filter_S : ∀ g : Fin 8 → ℝ, (∀ i ∉ S, g i = 0) → ∑ i ∈ S, g i = ∑ i : Fin 8, g i :=
    fun g hg => Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hg i hi
  have hs1 : ∑ i ∈ S, (Y i).ofLp a = 0 := by
    rw [sum_filter_S _ hza]
    have hc : (∑ i : Fin 8, Y i).ofLp a = 0 := by rw [hd3.1.1]; rfl
    simpa [PiLp.add_apply] using hc
  have hs2 : ∑ i ∈ S, (Y i).ofLp a ^ 2 = 8 / 3 := by
    rw [sum_filter_S _ fun i hi => by simp [hza i hi]]
    simpa [sq] using hd3.1.2 a a
  have hs3 : ∑ i ∈ S, (Y i).ofLp a ^ 3 = 0 := by
    rw [sum_filter_S _ fun i hi => by simp [hza i hi]]
    simpa [pow_three, mul_assoc] using hd3.2 a a a
  have hs4 : ∑ i ∈ S, (Y i).ofLp a * (Y i).ofLp 2 = 0 := by
    rw [sum_filter_S _ fun i hi => by simp [hza i hi]]
    simpa [ha2] using hd3.1.2 a 2
  have hs5 : ∑ i ∈ S, (Y i).ofLp a ^ 2 * (Y i).ofLp 2 = 0 := by
    rw [sum_filter_S _ fun i hi => by simp [hza i hi]]
    simpa [sq] using hd3.2 a a 2
  let e : Fin 4 ≃ S := (S.equivFinOfCardEq hcard).symm
  let x : Fin 4 → ℝ := fun k => (Y (e k).1).ofLp a
  let z : Fin 4 → ℝ := fun k => (Y (e k).1).ofLp 2
  have sum_e : ∀ g : Fin 8 → ℝ, ∑ k : Fin 4, g (e k).1 = ∑ i ∈ S, g i :=
    fun g => (Equiv.sum_comp e fun s : S => g s.1).trans (Finset.sum_coe_sort S g)
  have hsum_x : x 0 + x 1 + x 2 + x 3 = 0 := by
    rw [← Fin.sum_univ_four x]
    exact (sum_e fun i => (Y i).ofLp a).trans hs1
  have hsq_x : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 8 / 3 := by
    rw [← Fin.sum_univ_four fun k => x k ^ 2]
    exact (sum_e fun i => (Y i).ofLp a ^ 2).trans hs2
  have hcub_x : x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + x 3 ^ 3 = 0 := by
    rw [← Fin.sum_univ_four fun k => x k ^ 3]
    exact (sum_e fun i => (Y i).ofLp a ^ 3).trans hs3
  have hxz_x : x 0 * z 0 + x 1 * z 1 + x 2 * z 2 + x 3 * z 3 = 0 := by
    rw [← Fin.sum_univ_four fun k => x k * z k]
    exact (sum_e fun i => (Y i).ofLp a * (Y i).ofLp 2).trans hs4
  have hx2z_x : x 0 ^ 2 * z 0 + x 1 ^ 2 * z 1 + x 2 ^ 2 * z 2 + x 3 ^ 2 * z 3 = 0 := by
    rw [← Fin.sum_univ_four fun k => x k ^ 2 * z k]
    exact (sum_e fun i => (Y i).ofLp a ^ 2 * (Y i).ofLp 2).trans hs5
  have hunit_x : ∀ k : Fin 4, x k ^ 2 + z k ^ 2 = 1 := by
    intro k
    have hnorm : ∑ j : Fin 3, (Y (e k).1).ofLp j ^ 2 = 1 := by
      have hn : ‖Y (e k).1‖ ^ 2 = 1 := by rw [hunit (e k).1, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hn
      simpa only [RCLike.inner_apply, conj_trivial, ← sq] using hn
    have hsplit : ∑ j : Fin 3, (Y (e k).1).ofLp j ^ 2 =
        (Y (e k).1).ofLp a ^ 2 + (Y (e k).1).ofLp b ^ 2 + (Y (e k).1).ofLp 2 ^ 2 := by
      rcases (show a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 by
          fin_cases a <;> fin_cases b <;>
            (first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
              exact absurd rfl hab | exact absurd rfl ha2 | exact absurd rfl hb2)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Fin.sum_univ_three]
      · simp only [Fin.sum_univ_three]; ring
    rw [hsplit, hzb (e k).1 (e k).2, zero_pow (by norm_num), add_zero] at hnorm
    exact hnorm
  have hz_all := four_point_height_sq x z hsum_x hsq_x hcub_x hxz_x hx2z_x hunit_x
  intro i hi
  let k : Fin 4 := e.symm ⟨i, hi⟩
  have hek : (e k).1 = i := by simp [k]
  have := hz_all k
  simpa [z, hek] using this

end M327Work
open M327Work

theorem verifiedM327 (hM306 : M306) : M327 := by
  intro X hcfg hd3 hdeg
  have hd2_iso : IsDesign2 X := ⟨hd3.1.1, fun a b => by simpa using hd3.1.2 a b⟩
  obtain ⟨_, Q, hprod, hcards⟩ := hM306 8 (Or.inr rfl) X hcfg.2 hd2_iso hd3.2 hdeg
  let Y : Points 8 := fun i => Q (X i)
  have hunitY : UnitPoints Y := fun i => by simp [Y, Q.norm_map, hcfg.2 i]
  have hd3Y : Design3 Y := design3_of_orth Q hd3
  let S0 : Finset (Fin 8) := Finset.univ.filter (fun i => (Y i).ofLp 0 ≠ 0)
  let S1 : Finset (Fin 8) := Finset.univ.filter (fun i => (Y i).ofLp 1 ≠ 0)
  have hc0 : S0.card = 4 := by
    have hS : (S0 : Set (Fin 8)) = {i | (Y i).ofLp 0 ≠ 0} := by ext i; simp [S0]
    rw [← Set.ncard_coe_finset S0, hS]
    exact hcards 0 (by decide)
  have hc1 : S1.card = 4 := by
    have hS : (S1 : Set (Fin 8)) = {i | (Y i).ofLp 1 ≠ 0} := by ext i; simp [S1]
    rw [← Set.ncard_coe_finset S1, hS]
    exact hcards 1 (by decide)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    have h0 : (Y i).ofLp 0 ≠ 0 := (Finset.mem_filter.mp hi0).2
    have h1 : (Y i).ofLp 1 ≠ 0 := (Finset.mem_filter.mp hi1).2
    exact mul_ne_zero h0 h1 (hprod i)
  have huniv : S0 ∪ S1 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hc0, hc1]
    decide
  have hS0_orth : ∀ i ∈ S0, (Y i).ofLp 1 = 0 := fun i hi =>
    (mul_eq_zero.mp (hprod i)).resolve_left (Finset.mem_filter.mp hi).2
  have hS1_orth : ∀ i ∈ S1, (Y i).ofLp 0 = 0 := fun i hi =>
    (mul_eq_zero.mp (hprod i)).resolve_right (Finset.mem_filter.mp hi).2
  have hS0_out : ∀ i ∉ S0, (Y i).ofLp 0 = 0 := fun i hi =>
    by_contra fun hne => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  have hS1_out : ∀ i ∉ S1, (Y i).ofLp 1 = 0 := fun i hi =>
    by_contra fun hne => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  have hz0 := layer_z_sq Y hunitY hd3Y 0 1 (by decide) (by decide) (by decide) S0 hc0 hS0_orth hS0_out
  have hz1 := layer_z_sq Y hunitY hd3Y 1 0 (by decide) (by decide) (by decide) S1 hc1 hS1_orth hS1_out
  refine ⟨Q.symm (stdBasis 2), ?_, ?_⟩
  · simpa [Q.symm.norm_map] using norm_stdBasis 2
  · intro i
    have hin : inner ℝ (X i) (Q.symm (stdBasis 2)) = (Y i).ofLp 2 := by
      calc inner ℝ (X i) (Q.symm (stdBasis 2))
          = inner ℝ (Q.symm (Y i)) (Q.symm (stdBasis 2)) := by simp [Y]
        _ = inner ℝ (Y i) (stdBasis 2) := Q.symm.inner_map_map (Y i) (stdBasis 2)
        _ = (Y i).ofLp 2 := inner_stdBasis (Y i) 2
    rw [hin]
    have hiU : i ∈ S0 ∪ S1 := by rw [huniv]; exact Finset.mem_univ i
    rcases Finset.mem_union.mp hiU with hi0 | hi1
    · exact hz0 i hi0
    · exact hz1 i hi1

end Sphere.Proofs
