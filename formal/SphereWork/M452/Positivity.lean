import SphereWork.M452.Curvature
import SphereWork.M452.Formula

noncomputable section

open scoped BigOperators
open Sphere.Tasks Filter Topology

namespace Sphere.Proofs
namespace M452Curv

private lemma hasSum_deriv_shift {c : ℕ → ℝ} {x L : ℝ}
    (h : HasSum (fun j : ℕ => ((j : ℝ) + 1) * c (j + 1) * (1 + x) ^ j) L) :
    HasSum (fun k : ℕ => c k * ((k : ℝ) * (1 + x) ^ (k - 1))) L := by
  let f : ℕ → ℝ := fun k => c k * ((k : ℝ) * (1 + x) ^ (k - 1))
  have hf0 : f 0 = 0 := by simp [f]
  have hshift : HasSum (fun n : ℕ => f (n + 1)) L := by
    convert h using 1
    ext n
    simp [f]
    ring
  have := (hasSum_nat_add_iff' 1 (f := f) (g := L)).mp ?_
  · exact this
  · simpa [hf0] using hshift

private lemma hasSum_second_shift {c : ℕ → ℝ} {x L : ℝ}
    (h : HasSum (fun j : ℕ => ((j : ℝ) + 1) * ((j : ℝ) + 2) * c (j + 2) * (1 + x) ^ j) L) :
    HasSum (fun k : ℕ => c k * ((k : ℝ) * ((k : ℝ) - 1) * (1 + x) ^ (k - 2))) L := by
  let f : ℕ → ℝ := fun k => c k * ((k : ℝ) * ((k : ℝ) - 1) * (1 + x) ^ (k - 2))
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f]
  have hshift : HasSum (fun n : ℕ => f (n + 2)) L := by
    convert h using 1
    ext n
    simp [f]
    push_cast
    ring
  have := (hasSum_nat_add_iff' 2 (f := f) (g := L)).mp ?_
  · exact this
  · simpa [Finset.sum_range_succ, hf0, hf1] using hshift

private lemma hasDerivAt_one_add_pow (k : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t) ^ k) ((k : ℝ) * (1 + s) ^ (k - 1)) s := by
  have hbase : HasDerivAt (fun t : ℝ => 1 + t) 1 s := by
    simpa using (hasDerivAt_id s).const_add (1 : ℝ)
  have h := (hasDerivAt_pow k (1 + s)).comp s hbase
  simpa [Function.comp_def, mul_one] using h

private lemma hasDerivAt_one_add_pow' (k : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (k : ℝ) * (1 + t) ^ (k - 1))
      ((k : ℝ) * ((k : ℝ) - 1) * (1 + s) ^ (k - 2)) s := by
  rcases k with _ | _ | n
  · simpa using (hasDerivAt_const s (0 : ℝ))
  · simpa using (hasDerivAt_const s (1 : ℝ))
  · have hbase : HasDerivAt (fun t : ℝ => 1 + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    have hpow := hasDerivAt_pow (n + 1) (1 + s)
    have hcomp := hpow.comp s hbase
    have hmul := hcomp.const_mul ((n + 2 : ℕ) : ℝ)
    convert hmul using 1
    · ext t
      congr 2
    · push_cast
      ring


private lemma node_hasSum {c : ℕ → ℝ} {x F1v F2v A2 A1 : ℝ}
    (h1 : HasSum (fun k : ℕ => c k * ((k : ℝ) * (1 + x) ^ (k - 1))) F1v)
    (h2 : HasSum (fun k : ℕ => c k * ((k : ℝ) * ((k : ℝ) - 1) * (1 + x) ^ (k - 2))) F2v) :
    HasSum (fun k : ℕ => c k * (A2 * ((k : ℝ) * ((k : ℝ) - 1) * (1 + x) ^ (k - 2)) +
      A1 * ((k : ℝ) * (1 + x) ^ (k - 1)))) (A2 * F2v + A1 * F1v) := by
  have h := HasSum.add (HasSum.mul_left A2 h2) (HasSum.mul_left A1 h1)
  refine HasSum.congr_fun h ?_
  intro k
  ring

/-- Positivity of the curvature of a spectral function on the closed rectangle
with `a` at or above the first ring root. -/
theorem ringCurvature_pos_of_spectrum (hM401 : M401) (hM451 : M451)
    {f : ℝ → ℝ} (hf : Spectrum f) {a b u v : ℝ}
    (hbox : ringBox a b) (hroot : ∃ x, firstRingRoot x ∧ x ≤ a) (huv : (u : ℝ) ≠ 0 ∨ v ≠ 0) :
    0 < ringCurvature f a b u v := by
  obtain ⟨c, K, hc_nonneg, hc0, hc_pos, hseries, hderiv⟩ := spectrum_series_data hM401 hf
  have haI : a ∈ Set.Icc (0.21 : ℝ) 0.31 := hbox.1
  have hbI : b ∈ Set.Icc (0.58 : ℝ) 0.69 := hbox.2
  have habs_a : |a| < 1 := by
    have h1 : |a| ≤ 0.31 := by
      rw [abs_le]; constructor <;> norm_num <;> linarith [haI.1, haI.2]
    linarith
  have habs_b : |b| < 1 := by
    have hb0 : 0 ≤ b := by linarith [hbI.1]
    have hb1 : b ≤ 0.69 := hbI.2
    rw [abs_of_nonneg hb0]; linarith
  have hsep_ab : |a| < |b| := by
    have h1 : |a| ≤ 0.31 := by
      rw [abs_le]; constructor <;> norm_num <;> linarith [haI.1, haI.2]
    have h2 : 0.58 ≤ |b| := by
      calc (0.58 : ℝ) = 0.58 := rfl
        _ ≤ b := hbI.1
        _ ≤ |b| := le_abs_self b
    linarith
  have hcross := cross_abs_lt_one habs_a habs_b hsep_ab
  have hF : ∀ s : ℝ, |s| < 1 → HasDerivAt f (deriv f s) s := fun s hs => (hderiv s hs).1
  have hF1 : ∀ s : ℝ, |s| < 1 → HasDerivAt (deriv f) (iteratedDeriv 2 f s) s :=
    fun s hs => (hderiv s hs).2.1
  have hnode_data : ∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ => c k * ((k : ℝ) * (1 + x) ^ (k - 1))) (deriv f x) ∧
      HasSum (fun k : ℕ => c k * ((k : ℝ) * ((k : ℝ) - 1) * (1 + x) ^ (k - 2)))
        (iteratedDeriv 2 f x) := by
    intro x hx
    have hxI : x ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_of_lt (abs_lt.mp hx).1, (abs_lt.mp hx).2⟩
    exact ⟨hasSum_deriv_shift (hseries x hxI).2, hasSum_second_shift (hderiv x hx).2.2⟩
  -- notation from the formula
  let r := Real.sqrt (1 - a ^ 2)
  let R := Real.sqrt (1 - b ^ 2)
  let w := r * R
  let A := a * R / r
  let B := b * r / R
  let ua := (3 * a ^ 2 - 1) / 2
  let vb := (3 * b ^ 2 - 1) / 2
  let cc := -a * b + w / 2
  let dd := -a * b - w
  let p := b + A / 2
  let q := a + B / 2
  let hA := R / (2 * r ^ 3)
  let hB := r / (2 * R ^ 3)
  let hC := 1 - a * b / (2 * w)
  have hua : |ua| < 1 := quad_node_abs_lt_one habs_a
  have hvb : |vb| < 1 := quad_node_abs_lt_one habs_b
  have hcc : |cc| < 1 := by
    dsimp [cc, w, r, R]
    convert hcross.1 using 1
    ring
  have hdd : |dd| < 1 := by
    dsimp [dd, w, r, R]
    convert hcross.2 using 1
    ring
  have hformula := ringCurvature_eq_nodes (a := a) (b := b) (u := u) (v := v)
    ⟨haI.1, haI.2⟩ ⟨hbI.1, hbI.2⟩ (F := f) (F1 := deriv f) (F2 := iteratedDeriv 2 f) hF hF1
  dsimp only at hformula
  -- each of the six node contributions
  have h1 := node_hasSum (c := c) (x := a) (F1v := deriv f a) (F2v := iteratedDeriv 2 f a)
    (A2 := u ^ 2) (A1 := 0) (hnode_data a habs_a).1 (hnode_data a habs_a).2
  have h2 := node_hasSum (c := c) (x := -b) (F1v := deriv f (-b)) (F2v := iteratedDeriv 2 f (-b))
    (A2 := (-v) ^ 2) (A1 := 0)
    (by simpa [abs_neg] using (hnode_data (-b) (by simpa [abs_neg] using habs_b)).1)
    (by simpa [abs_neg] using (hnode_data (-b) (by simpa [abs_neg] using habs_b)).2)
  have h3 := node_hasSum (c := c) (x := ua) (F1v := deriv f ua) (F2v := iteratedDeriv 2 f ua)
    (A2 := (3 * a * u) ^ 2) (A1 := 3 * u ^ 2)
    (hnode_data ua hua).1 (hnode_data ua hua).2
  have h4 := node_hasSum (c := c) (x := vb) (F1v := deriv f vb) (F2v := iteratedDeriv 2 f vb)
    (A2 := (3 * b * v) ^ 2) (A1 := 3 * v ^ 2)
    (hnode_data vb hvb).1 (hnode_data vb hvb).2
  have h5 := node_hasSum (c := c) (x := cc) (F1v := deriv f cc) (F2v := iteratedDeriv 2 f cc)
    (A2 := 2 * (-p * u - q * v) ^ 2) (A1 := 2 * (-u ^ 2 * hA - 2 * u * v * hC - v ^ 2 * hB))
    (hnode_data cc hcc).1 (hnode_data cc hcc).2
  have h6 := node_hasSum (c := c) (x := dd) (F1v := deriv f dd) (F2v := iteratedDeriv 2 f dd)
    (A2 := ((-b + A) * u + (-a + B) * v) ^ 2)
    (A1 := (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB)))
    (hnode_data dd hdd).1 (hnode_data dd hdd).2
  have s12 := HasSum.add h1 h2
  have s123 := HasSum.add s12 h3
  have s1234 := HasSum.add s123 h4
  have s12345 := HasSum.add s1234 h5
  have s123456 := HasSum.add s12345 h6
  have hsum_nodes := HasSum.mul_left 3 s123456
  -- turn this into a series for the curvature of f
  have hcurv_series : HasSum (fun k : ℕ => c k * (3 *
      ((((k : ℝ) * ((k : ℝ) - 1) * (1 + a) ^ (k - 2)) * u ^ 2) +
       (((k : ℝ) * ((k : ℝ) - 1) * (1 + (-b)) ^ (k - 2)) * (-v) ^ 2) +
       (((k : ℝ) * ((k : ℝ) - 1) * (1 + ua) ^ (k - 2)) * (3 * a * u) ^ 2 +
         ((k : ℝ) * (1 + ua) ^ (k - 1)) * (3 * u ^ 2)) +
       (((k : ℝ) * ((k : ℝ) - 1) * (1 + vb) ^ (k - 2)) * (3 * b * v) ^ 2 +
         ((k : ℝ) * (1 + vb) ^ (k - 1)) * (3 * v ^ 2)) +
       2 * (((k : ℝ) * ((k : ℝ) - 1) * (1 + cc) ^ (k - 2)) * (-p * u - q * v) ^ 2 +
         ((k : ℝ) * (1 + cc) ^ (k - 1)) * (-u ^ 2 * hA - 2 * u * v * hC - v ^ 2 * hB)) +
       (((k : ℝ) * ((k : ℝ) - 1) * (1 + dd) ^ (k - 2)) *
           ((-b + A) * u + (-a + B) * v) ^ 2 +
         ((k : ℝ) * (1 + dd) ^ (k - 1)) *
           (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB))))))
      (ringCurvature f a b u v) := by
    rw [hformula]
    dsimp only [ua, vb, cc, dd, p, q, hA, hB, hC, A, B, w, r, R] at hsum_nodes ⊢
    convert hsum_nodes using 1
    · ext k
      ring
    · ring
  -- identify each term with c k * ringCurvature (1+s)^k
  have hcurv_series' : HasSum (fun k : ℕ => c k * ringCurvature (fun s : ℝ => (1 + s) ^ k) a b u v)
      (ringCurvature f a b u v) := by
    convert hcurv_series using 1
    ext k
    congr 1
    have hpF : ∀ s : ℝ, |s| < 1 →
        HasDerivAt (fun t : ℝ => (1 + t) ^ k) ((k : ℝ) * (1 + s) ^ (k - 1)) s :=
      fun s _ => hasDerivAt_one_add_pow k s
    have hpF1 : ∀ s : ℝ, |s| < 1 →
        HasDerivAt (fun t : ℝ => (k : ℝ) * (1 + t) ^ (k - 1))
          ((k : ℝ) * ((k : ℝ) - 1) * (1 + s) ^ (k - 2)) s :=
      fun s _ => hasDerivAt_one_add_pow' k s
    have hk := ringCurvature_eq_nodes (a := a) (b := b) (u := u) (v := v)
      ⟨haI.1, haI.2⟩ ⟨hbI.1, hbI.2⟩ (F := fun s : ℝ => (1 + s) ^ k)
      (F1 := fun s : ℝ => (k : ℝ) * (1 + s) ^ (k - 1))
      (F2 := fun s : ℝ => (k : ℝ) * ((k : ℝ) - 1) * (1 + s) ^ (k - 2)) hpF hpF1
    dsimp only at hk
    rw [hk]
    ring
  have hconst0 : ringCurvature (fun s : ℝ => (1 + s) ^ 0) a b u v = 0 := by
    unfold ringCurvature
    have hring : (fun t : ℝ => ringEnergy (fun s : ℝ => (1 + s) ^ 0) (a + t * u) (-(b + t * v))) =
        fun _ => 21 := by
      ext t
      simp [ringEnergy]
      ring
    rw [hring, iteratedDeriv_const]
    norm_num
  -- positivity from nonnegative terms and the k=2 term
  have hR_nonneg : ∀ k : ℕ, 0 ≤ c k * ringCurvature (fun s : ℝ => (1 + s) ^ k) a b u v := by
    intro k
    by_cases hk0 : k = 0
    · subst k
      rw [hconst0, mul_zero]
    · by_cases hk1 : k = 1
      · subst k
        have hnon0 := (hM451 a b u v hbox hroot huv).1
        have hnon : 0 ≤ ringCurvature (fun s : ℝ => (1 + s) ^ 1) a b u v := by
          simpa [pow_one] using hnon0
        exact mul_nonneg (hc_nonneg 1) hnon
      · have hk2 : 2 ≤ k := by omega
        have hpos := (hM451 a b u v hbox hroot huv).2 k hk2
        exact mul_nonneg (hc_nonneg k) hpos.le
  have hpartial : (∑ k ∈ Finset.range 3, c k * ringCurvature (fun s : ℝ => (1 + s) ^ k) a b u v) ≤
      ringCurvature f a b u v :=
    sum_le_hasSum (Finset.range 3) (fun k _ => hR_nonneg k) hcurv_series'
  have h2pos : 0 < c 2 * ringCurvature (fun s : ℝ => (1 + s) ^ 2) a b u v := by
    exact mul_pos (hc_pos 2 (by norm_num)) ((hM451 a b u v hbox hroot huv).2 2 (by norm_num))
  have hsum_pos : 0 < ∑ k ∈ Finset.range 3, c k * ringCurvature (fun s : ℝ => (1 + s) ^ k) a b u v := by
    have hsplit : (∑ k ∈ Finset.range 3, c k * ringCurvature (fun s : ℝ => (1 + s) ^ k) a b u v) =
        c 1 * ringCurvature (fun s : ℝ => (1 + s) ^ 1) a b u v +
        c 2 * ringCurvature (fun s : ℝ => (1 + s) ^ 2) a b u v := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [hconst0, mul_zero, zero_add]
      ring
    rw [hsplit]
    have h1 : 0 ≤ c 1 * ringCurvature (fun s : ℝ => (1 + s) ^ 1) a b u v := hR_nonneg 1
    linarith
  exact lt_of_lt_of_le hsum_pos hpartial

end M452Curv
end Sphere.Proofs
