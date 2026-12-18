import SphereWork.M819.Oct
import SphereWork.M819.GroupAction

noncomputable section
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

/-- The sign of the layer at angle index `k`: `+1` on the top layer (even `k`)
and `-1` on the bottom layer (odd `k`). -/
def eps (k : Fin 8) : ℝ := (-1 : ℝ) ^ (k : ℕ)

lemma eps_eq_one_or_neg (k : Fin 8) : eps k = 1 ∨ eps k = -1 := by
  fin_cases k <;> norm_num [eps]

lemma eps_eq_neg_of_ne {i j : Fin 8} (h : eps i ≠ eps j) : eps j = -eps i := by
  rcases eps_eq_one_or_neg i with hi | hi <;> rcases eps_eq_one_or_neg j with hj | hj
  · exact absurd (by rw [hi, hj]) h
  · simpa [hi, hj]
  · simpa [hi, hj]
  · exact absurd (by rw [hi, hj]) h

lemma eps_eq_iff_parity (a b : Fin 8) : eps a = eps b ↔ a.val % 2 = b.val % 2 := by
  fin_cases a <;> fin_cases b <;> norm_num [eps]

/-- The eight antiprism vertices, indexed in angle order around the axis. -/
def vpt (r z t : ℝ) (k : Fin 8) : E :=
  xyz (r * oct t k 0) (r * oct t k 1) (eps k * z)

private lemma coords_combo_eq_zero {x0 x1 y0 y1 : ℝ}
    (hdet : x0 * y1 - x1 * y0 ≠ 0) {a b : ℝ}
    (hx : a * x0 + b * y0 = 0) (hy : a * x1 + b * y1 = 0) :
    a = 0 ∧ b = 0 := by
  have ha : a * (x0 * y1 - x1 * y0) = 0 := by
    linear_combination y1 * hx - y0 * hy
  have hb : b * (x0 * y1 - x1 * y0) = 0 := by
    linear_combination x0 * hy - x1 * hx
  exact ⟨(mul_eq_zero.mp ha).resolve_right hdet, (mul_eq_zero.mp hb).resolve_right hdet⟩

private lemma combo_same {a b c s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : a * s + b * s + c * s = 0) : a + b + c = 0 := by
  rcases hs with rfl | rfl <;> linarith

private lemma combo_two {a b c s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : a * s + b * s + c * (-s) = 0) : a + b - c = 0 := by
  rcases hs with rfl | rfl <;> linarith

private lemma combo_outer {a b c s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : a * s + b * (-s) + c * s = 0) : a - b + c = 0 := by
  rcases hs with rfl | rfl <;> linarith

private lemma combo_last {a b c s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : a * (-s) + b * s + c * s = 0) : -a + b + c = 0 := by
  rcases hs with rfl | rfl <;> linarith

/-- Any three distinct points of `vpt` are linearly independent. -/
private lemma vpt_linindep {r z t : ℝ} (hr : 0 < r) (hz : 0 < z)
    (ht2 : t ^ 2 = 1 / 2) (ht0 : 0 < t) (ht1 : t < 1)
    {i j k : Fin 8} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : ℝ}
    (h : a • vpt r z t i + b • vpt r z t j + c • vpt r z t k = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hx0 := congrArg (fun x : E => x 0) h
  have hx1 := congrArg (fun x : E => x 1) h
  have hx2 := congrArg (fun x : E => x 2) h
  simp [vpt, xyz, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx0 hx1 hx2
  have hu0 : a * oct t i 0 + b * oct t j 0 + c * oct t k 0 = 0 := by
    have h' : r * (a * oct t i 0 + b * oct t j 0 + c * oct t k 0) = 0 := by
      rw [← hx0]; ring
    exact (mul_eq_zero.mp h').resolve_left hr.ne'
  have hu1 : a * oct t i 1 + b * oct t j 1 + c * oct t k 1 = 0 := by
    have h' : r * (a * oct t i 1 + b * oct t j 1 + c * oct t k 1) = 0 := by
      rw [← hx1]; ring
    exact (mul_eq_zero.mp h').resolve_left hr.ne'
  have hsign : a * eps i + b * eps j + c * eps k = 0 := by
    have h' : z * (a * eps i + b * eps j + c * eps k) = 0 := by
      rw [← hx2]; ring
    exact (mul_eq_zero.mp h').resolve_left hz.ne'
  have hdiffdet := oct_det_ne_zero ht2 ht0 hij hik hjk
  have hs : eps i = 1 ∨ eps i = -1 := eps_eq_one_or_neg i
  by_cases heij : eps i = eps j
  · by_cases heik : eps i = eps k
    · -- all signs equal
      have hsgn : a * eps i + b * eps i + c * eps i = 0 := by
        simpa [← heij, ← heik] using hsign
      have hsum : a + b + c = 0 := combo_same hs hsgn
      have h0 : a * (oct t i 0 - oct t k 0) + b * (oct t j 0 - oct t k 0) = 0 := by
        linear_combination hu0 - oct t k 0 * hsum
      have h1 : a * (oct t i 1 - oct t k 1) + b * (oct t j 1 - oct t k 1) = 0 := by
        linear_combination hu1 - oct t k 1 * hsum
      have hdet' : (oct t i 0 - oct t k 0) * (oct t j 1 - oct t k 1) -
          (oct t i 1 - oct t k 1) * (oct t j 0 - oct t k 0) ≠ 0 := by
        convert hdiffdet using 1; ring
      obtain ⟨ha, hb⟩ := coords_combo_eq_zero hdet' h0 h1
      exact ⟨ha, hb, by linarith⟩
    · -- two equal (i,j) and k opposite
      have hk_eq : eps k = -eps i := eps_eq_neg_of_ne heik
      have hsgn : a * eps i + b * eps i + c * (-eps i) = 0 := by
        simpa [← heij, hk_eq] using hsign
      have hsum : a + b - c = 0 := combo_two hs hsgn
      have hc : c = a + b := by linarith
      have h0 : a * (oct t i 0 + oct t k 0) + b * (oct t j 0 + oct t k 0) = 0 := by
        have h' := hu0
        rw [hc] at h'
        linear_combination h'
      have h1 : a * (oct t i 1 + oct t k 1) + b * (oct t j 1 + oct t k 1) = 0 := by
        have h' := hu1
        rw [hc] at h'
        linear_combination h'
      have hpar : i.val % 2 = j.val % 2 ∧ i.val % 2 ≠ k.val % 2 :=
        ⟨(eps_eq_iff_parity i j).mp heij,
          fun hp => heik ((eps_eq_iff_parity i k).mpr hp)⟩
      have hdet' : (oct t i 0 + oct t k 0) * (oct t j 1 + oct t k 1) -
          (oct t i 1 + oct t k 1) * (oct t j 0 + oct t k 0) ≠ 0 :=
        oct_det_plus_ne_zero ht2 ht0 hij hik hjk hpar
      obtain ⟨ha, hb⟩ := coords_combo_eq_zero hdet' h0 h1
      exact ⟨ha, hb, by linarith⟩
  · have hi_ne_k_or : eps i = eps k ∨ eps j = eps k := by
      rcases eps_eq_one_or_neg i with hi | hi <;>
      rcases eps_eq_one_or_neg j with hj | hj <;>
      rcases eps_eq_one_or_neg k with hk | hk <;> simp_all
    rcases hi_ne_k_or with heik | hejk
    · -- i,k equal and j opposite
      have hj_eq : eps j = -eps i := eps_eq_neg_of_ne heij
      have hsgn : a * eps i + b * (-eps i) + c * eps i = 0 := by
        simpa [hj_eq, heik] using hsign
      have hsum : a - b + c = 0 := combo_outer hs hsgn
      have hb : b = a + c := by linarith
      have h0 : a * (oct t i 0 + oct t j 0) + c * (oct t k 0 + oct t j 0) = 0 := by
        have h' := hu0
        rw [hb] at h'
        linear_combination h'
      have h1 : a * (oct t i 1 + oct t j 1) + c * (oct t k 1 + oct t j 1) = 0 := by
        have h' := hu1
        rw [hb] at h'
        linear_combination h'
      have hpar : i.val % 2 = k.val % 2 ∧ i.val % 2 ≠ j.val % 2 :=
        ⟨(eps_eq_iff_parity i k).mp heik,
          fun hp => heij ((eps_eq_iff_parity i j).mpr hp)⟩
      have hdet' : (oct t i 0 + oct t j 0) * (oct t k 1 + oct t j 1) -
          (oct t i 1 + oct t j 1) * (oct t k 0 + oct t j 0) ≠ 0 :=
        oct_det_plus_ne_zero ht2 ht0 hik hij (Ne.symm hjk) hpar
      obtain ⟨ha, hc⟩ := coords_combo_eq_zero hdet' h0 h1
      exact ⟨ha, by linarith, hc⟩
    · -- j,k equal and i opposite
      have hi_eq : eps i = -eps j := by
        have h := eps_eq_neg_of_ne heij
        linarith
      have hsgn : a * (-eps j) + b * eps j + c * eps j = 0 := by
        simpa [hi_eq, hejk] using hsign
      have hsj : eps j = 1 ∨ eps j = -1 := eps_eq_one_or_neg j
      have hsum : -a + b + c = 0 := combo_last hsj hsgn
      have ha : a = b + c := by linarith
      have h0 : b * (oct t j 0 + oct t i 0) + c * (oct t k 0 + oct t i 0) = 0 := by
        have h' := hu0
        rw [ha] at h'
        linear_combination h'
      have h1 : b * (oct t j 1 + oct t i 1) + c * (oct t k 1 + oct t i 1) = 0 := by
        have h' := hu1
        rw [ha] at h'
        linear_combination h'
      have hpar : j.val % 2 = k.val % 2 ∧ j.val % 2 ≠ i.val % 2 :=
        ⟨(eps_eq_iff_parity j k).mp hejk,
          fun hp => heij ((eps_eq_iff_parity j i).mpr hp).symm⟩
      have hdet' : (oct t j 0 + oct t i 0) * (oct t k 1 + oct t i 1) -
          (oct t j 1 + oct t i 1) * (oct t k 0 + oct t i 0) ≠ 0 :=
        oct_det_plus_ne_zero ht2 ht0 hjk (Ne.symm hij) (Ne.symm hik) hpar
      obtain ⟨hb, hc⟩ := coords_combo_eq_zero hdet' h0 h1
      exact ⟨by linarith, hb, hc⟩

/-- The index permutation taking the standard order of `explicitAntiprism` to
the angular order of `vpt`. -/
def ang (i : Fin 8) : Fin 8 :=
  if h : i.val < 4 then ⟨2 * i.val, by omega⟩
  else ⟨2 * i.val - 7, by have h8 := i.isLt; omega⟩

lemma ang_injective : Function.Injective ang := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [ang] at h ⊢

private lemma explicitAntiprism_eq_vpt {h : ℝ} (hh0 : 0 ≤ h) (i : Fin 8) :
    explicitAntiprism h i = vpt (Real.sqrt (1 - h)) (Real.sqrt h) (Real.sqrt 2 / 2) (ang i) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv : Real.sqrt 2 / 2 = (2 : ℝ)⁻¹ * Real.sqrt 2 := by ring
  fin_cases i <;>
    simp [explicitAntiprism, vpt, ang, oct, xyz, eps, hdiv] <;>
    ring_nf <;> simp [hs2]

/-- Any three distinct vertices of the antiprism are linearly independent. -/
lemma antiprism_three_linindep {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {i j k : Fin 8} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    LinearIndependent ℝ ![antiprism h i, antiprism h j, antiprism h k] := by
  have hr : 0 < Real.sqrt (1 - h) := Real.sqrt_pos.mpr (sub_pos.mpr hh1)
  have hz : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
  have ht2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have htpos : 0 < Real.sqrt 2 / 2 := by positivity
  have htlt : Real.sqrt 2 / 2 < 1 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2, hs2]
  rw [antiprism_eq_explicit hh0.le]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • explicitAntiprism h i + c 1 • explicitAntiprism h j +
      c 2 • explicitAntiprism h k = 0 := by
    simpa [Fin.sum_univ_three] using hc
  have hsum' : c 0 • vpt (Real.sqrt (1 - h)) (Real.sqrt h) (Real.sqrt 2 / 2) (ang i) +
      c 1 • vpt (Real.sqrt (1 - h)) (Real.sqrt h) (Real.sqrt 2 / 2) (ang j) +
      c 2 • vpt (Real.sqrt (1 - h)) (Real.sqrt h) (Real.sqrt 2 / 2) (ang k) = 0 := by
    simpa [explicitAntiprism_eq_vpt hh0.le] using hsum
  have hai : ang i ≠ ang j := fun h => hij (ang_injective h)
  have hak : ang i ≠ ang k := fun h => hik (ang_injective h)
  have hajk : ang j ≠ ang k := fun h => hjk (ang_injective h)
  obtain ⟨h0, h1, h2⟩ := vpt_linindep hr hz ht2 htpos htlt hai hak hajk hsum'
  intro l
  fin_cases l
  · exact h0
  · exact h1
  · exact h2

/-- No mirror of the antiprism fixes four or more vertices. -/
lemma antiprism_no_four_fixed {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ∀ u : E, ‖u‖ = 1 → (fixed (antiprism h) u).ncard < 4 := by
  intro u hu
  by_contra hge
  push Not at hge
  let X := antiprism h
  have hXconf : Configuration X := antiprism_config hh0 hh1
  have hXinj : Function.Injective X := hXconf.1
  let S : Finset (Fin 8) :=
    Finset.univ.filter (fun i => reflection u (X i) = X i)
  have hS_eq : (fixed X u).ncard = S.card := by
    have hset : fixed X u = X '' (S : Set (Fin 8)) := by
      ext x
      constructor
      · rintro ⟨⟨i, rfl⟩, hfix⟩
        exact ⟨i, by simp [S, hfix], rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hi' : reflection u (X i) = X i := by
          simpa [S] using (Finset.mem_filter.mp hi).2
        exact ⟨⟨i, rfl⟩, hi'⟩
    rw [hset, Set.ncard_image_of_injective _ hXinj, Set.ncard_coe_finset]
  have hS4 : 4 ≤ S.card := by
    rw [← hS_eq]
    exact hge
  have hS3 : 3 ≤ S.card := by omega
  have hSpos : 0 < S.card := by omega
  obtain ⟨i, hiS⟩ := Finset.card_pos.mp hSpos
  have hS1 : 0 < (S.erase i).card := by
    rw [Finset.card_erase_of_mem hiS]; omega
  obtain ⟨j, hjS⟩ := Finset.card_pos.mp hS1
  obtain ⟨hij_ne, hjS'⟩ := Finset.mem_erase.mp hjS
  have hS2 : 0 < ((S.erase i).erase j).card := by
    rw [Finset.card_erase_of_mem hjS, Finset.card_erase_of_mem hiS]; omega
  obtain ⟨k, hkS⟩ := Finset.card_pos.mp hS2
  obtain ⟨hjk_ne, hkS''⟩ := Finset.mem_erase.mp hkS
  obtain ⟨hik_ne, hkS'⟩ := Finset.mem_erase.mp hkS''
  have hij : i ≠ j := Ne.symm hij_ne
  have hik : i ≠ k := Ne.symm hik_ne
  have hjk : j ≠ k := Ne.symm hjk_ne
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    norm_num at hu
  have inner_zero : ∀ m ∈ S, ⟪X m, u⟫ = 0 := by
    intro m hm
    have hfix : reflection u (X m) = X m := by
      simpa [S] using (Finset.mem_filter.mp hm).2
    have hfix' : X m - (2 * ⟪X m, u⟫) • u = X m := by
      simpa [reflection] using hfix
    have hc : (2 * ⟪X m, u⟫) • u = 0 := by
      have h := congrArg (fun y : E => y - X m) hfix'
      have h2 : -((2 * ⟪X m, u⟫) • u) = 0 := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
      exact neg_eq_zero.mp h2
    have hcoef : 2 * ⟪X m, u⟫ = 0 := by
      rcases smul_eq_zero.mp hc with h2 | h2
      · exact h2
      · exact (hu0 h2).elim
    linarith
  have hlin := antiprism_three_linindep hh0 hh1 hij hik hjk
  have hspan : Submodule.span ℝ (Set.range ![antiprism h i, antiprism h j, antiprism h k]) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank (by rw [finrank_euclideanSpace_fin]; simp)
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap
  have hle : Submodule.span ℝ (Set.range ![antiprism h i, antiprism h j, antiprism h k]) ≤
      LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro x ⟨l, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ⟪u, ![antiprism h i, antiprism h j, antiprism h k] l⟫ = 0
    rw [real_inner_comm]
    fin_cases l
    · exact inner_zero i hiS
    · exact inner_zero j hjS'
    · exact inner_zero k hkS'
  have hu_ker : u ∈ LinearMap.ker f := by
    apply hle
    rw [hspan]
    exact Submodule.mem_top
  have huu : ⟪u, u⟫ = 0 := by
    simpa [f] using hu_ker
  rw [real_inner_self_eq_norm_sq, hu] at huu
  norm_num at huu

end Sphere.Proofs.M819Work
