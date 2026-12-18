import SphereTasks.Part8AB
import SphereWork.M815.Frame
import SphereWork.M815.Gram
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# M815: closed-domain classification of mirror-symmetric 2-designs

This file adapts the forward classification of M811 so that injectivity is not
assumed: the pairing permutation and the positive-height representatives are
supplied from a limit of configurations.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Real Classical

namespace Sphere.Work.M815
open Sphere Sphere.Tasks

/-- Standard mirror pairing: fixes `0` and swaps `1↔2`, `3↔4`, `5↔6`. -/
def stdPair : Equiv.Perm (Fin 7) :=
  Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6

theorem stdPair_zero : stdPair 0 = 0 := by decide
theorem stdPair_one : stdPair 1 = 2 := by decide
theorem stdPair_two : stdPair 2 = 1 := by decide
theorem stdPair_three : stdPair 3 = 4 := by decide
theorem stdPair_four : stdPair 4 = 3 := by decide
theorem stdPair_five : stdPair 5 = 6 := by decide
theorem stdPair_six : stdPair 6 = 5 := by decide

theorem stdPair_invol : ∀ i, stdPair (stdPair i) = i := by decide

private lemma card_nonfixed_of_fixed_eq_one {σ : Equiv.Perm (Fin 7)}
    (hfix : (Finset.univ.filter (fun i : Fin 7 => σ i = i)).card = 1) :
    (Finset.univ.filter (fun i : Fin 7 => σ i ≠ i)).card = 6 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7)))
    (p := fun i : Fin 7 => σ i = i)
  have hnot : Finset.univ.filter (fun i : Fin 7 => ¬ σ i = i) =
      Finset.univ.filter (fun i : Fin 7 => σ i ≠ i) := by simp
  rw [hfix, hnot, Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma cycleType_card_three {σ : Equiv.Perm (Fin 7)}
    (hσpow : σ ^ 2 = 1)
    (hcard : (Finset.univ.filter (fun i : Fin 7 => σ i ≠ i)).card = 6) :
    σ.cycleType.card = 3 := by
  have h1 := Equiv.Perm.cycleType_of_pow_prime_eq_one (σ := σ) (p := 2) hσpow
  have hsum := σ.sum_cycleType
  have hsupp : σ.support = Finset.univ.filter (fun i : Fin 7 => σ i ≠ i) := rfl
  rw [h1, Multiset.sum_replicate, hsupp, hcard] at hsum
  simp only [smul_eq_mul] at hsum
  omega

/-- Any permutation which is an involution with exactly one fixed point is
conjugate to `stdPair`. -/
theorem conj_stdPair (σ : Equiv.Perm (Fin 7))
    (hσ2 : ∀ i, σ (σ i) = i) (hfix : (Finset.univ.filter (fun i : Fin 7 => σ i = i)).card = 1) :
    ∃ τ : Equiv.Perm (Fin 7), ∀ i, τ (σ i) = stdPair (τ i) := by
  have hσpow : σ ^ 2 = 1 := by
    ext i
    simp [pow_two, hσ2 i]
  have hstdpow : stdPair ^ 2 = 1 := by
    ext i
    simp [pow_two, stdPair_invol i]
  have hcard_σ : σ.cycleType.card = 3 :=
    cycleType_card_three hσpow (card_nonfixed_of_fixed_eq_one hfix)
  have hcard_std : stdPair.cycleType.card = 3 := by
    apply cycleType_card_three hstdpow
    decide
  have hct : σ.cycleType = stdPair.cycleType := by
    have hrepσ := Equiv.Perm.cycleType_of_pow_prime_eq_one (σ := σ) (p := 2) hσpow
    have hrepstd := Equiv.Perm.cycleType_of_pow_prime_eq_one (σ := stdPair) (p := 2) hstdpow
    rw [hrepσ, hrepstd, hcard_σ, hcard_std]
  have hconj : IsConj σ stdPair := (Equiv.Perm.isConj_iff_cycleType_eq).mpr hct
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  refine ⟨c, fun i => ?_⟩
  have h := congrArg (fun p : Equiv.Perm (Fin 7) => p (c i)) hc
  simpa [Equiv.Perm.mul_apply] using h

/-- Closed-domain version of M811 forward: the pairing data and unit norms are
assumed, injectivity is not. -/
theorem forward_closed {X : Points 7} (hunit : ∀ i, ‖X i‖ = 1)
    {u : E} (hu : ‖u‖ = 1) (i0 : Fin 7) (pr : Fin 7 → Fin 7) (e : Fin 3 → Fin 7)
    (z0 : ⟪X i0, u⟫ = 0) (hpr : ∀ i, X (pr i) = reflection u (X i))
    (hpp : ∀ i, pr (pr i) = i) (he : Function.Injective e)
    (hpos : ∀ j, 0 < ⟪X (e j), u⟫) (hd : IsDesign2 X) :
    ∃ v, arcRange v ∧ ∃ Q : O, ∃ τ : Equiv.Perm (Fin 7),
      ∀ i, X i = Q (designArc v (τ i)) := by
  have huu := inner_uu hu
  have zp : ∀ i, ⟪X (pr i), u⟫ = -⟪X i, u⟫ := fun i => by rw [hpr, refl_inner_u hu]
  -- orthogonal frame
  obtain ⟨f, hf⟩ : ∃ f, f = X i0 := ⟨_, rfl⟩
  have hff : ⟪f, f⟫ = 1 := by rw [hf, real_inner_self_eq_norm_sq, hunit i0]; norm_num
  have hfu : ⟪f, u⟫ = 0 := by rw [hf]; exact z0
  have huf : ⟪u, f⟫ = 0 := by rw [real_inner_comm]; exact hfu
  obtain ⟨w, hw⟩ : ∃ w, w = cross u f := ⟨_, rfl⟩
  have hww : ⟪w, w⟫ = 1 := by rw [hw]; exact cross_self u f huu hff huf
  have hwu : ⟪w, u⟫ = 0 := by rw [hw]; exact cross_u u f
  have hwf : ⟪w, f⟫ = 0 := by rw [hw]; exact cross_f u f
  have hfw : ⟪f, w⟫ = 0 := by rw [real_inner_comm]; exact hwf
  have par := parseval f w u hff hww huu hfw hfu hwu
  have hbij (τ : Equiv.Perm (Fin 3)) : Function.Bijective (ρ i0 pr (e ∘ τ)) :=
    Finite.injective_iff_bijective.mp
      (ρ_injective (z := fun i => ⟪X i, u⟫) z0 (fun j => hpos (τ j)) zp (he.comp τ.injective)
        hpp)
  have hb1 : Function.Bijective (ρ i0 pr e) := hbij 1
  -- design equations for the three pairs
  have xp (i : Fin 7) : ⟪X (pr i), f⟫ = ⟪X i, f⟫ := by rw [hpr, refl_inner _ _ hfu]
  have yp (i : Fin 7) : ⟪X (pr i), w⟫ = ⟪X i, w⟫ := by rw [hpr, refl_inner _ _ hwu]
  have x0 : ⟪X i0, f⟫ = 1 := by rw [← hf]; exact hff
  have y0 : ⟪X i0, w⟫ = 0 := by rw [← hf]; exact hfw
  have m1 := mean_zero hd f
  have m2 := mean_zero hd w
  have m3 := moment hd f f
  have m4 := moment hd w w
  have m5 := moment hd f w
  rw [resum hb1 (fun i => ⟪X i, f⟫)] at m1
  rw [resum hb1 (fun i => ⟪X i, w⟫)] at m2
  rw [resum hb1 (fun i => ⟪X i, f⟫ * ⟪X i, f⟫)] at m3
  rw [resum hb1 (fun i => ⟪X i, w⟫ * ⟪X i, w⟫)] at m4
  rw [resum hb1 (fun i => ⟪X i, f⟫ * ⟪X i, w⟫)] at m5
  simp only [xp, yp, x0, y0, hff, hww, hfw] at m1 m2 m3 m4 m5
  norm_num at m3 m4 m5
  obtain ⟨τ, ε, v, hε, hv, hmatch⟩ := classify_xy (fun j => ⟪X (e j), f⟫)
    (fun j => ⟪X (e j), w⟫) (by linear_combination (1 / 2 : ℝ) * m1)
    (by linear_combination (1 / 2 : ℝ) * m2) (by linear_combination (1 / 2 : ℝ) * m3)
    (by linear_combination (1 / 2 : ℝ) * m4) (by linear_combination (1 / 2 : ℝ) * m5)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have cx (j : Fin 3) : ⟪X (e (τ j)), f⟫ = ax v j := (hmatch j).1
  have cy (j : Fin 3) : ⟪X (e (τ j)), w⟫ = ε * ay v j := (hmatch j).2
  have cz (j : Fin 3) : ⟪X (e (τ j)), u⟫ = ah v j := by
    have hn := par (X (e (τ j))) (X (e (τ j)))
    rw [real_inner_self_eq_norm_sq, hunit, cx, cy] at hn
    have hsq : ⟪X (e (τ j)), u⟫ ^ 2 = 1 - ax v j ^ 2 - ay v j ^ 2 := by
      linear_combination (-1 : ℝ) * hn - (ay v j ^ 2) * hε2
    simp only [ah, ← hsq]
    exact (Real.sqrt_sq (hpos (τ j)).le).symm
  have coord (k : Fin 7) : ⟪X (ρ i0 pr (e ∘ τ) k), f⟫ = designArc v k 0 ∧
      ⟪X (ρ i0 pr (e ∘ τ) k), w⟫ = ε * designArc v k 1 ∧
      ⟪X (ρ i0 pr (e ∘ τ) k), u⟫ = designArc v k 2 := by
    fin_cases k <;>
      simp [ρ0, ρ1, ρ2, ρ3, ρ4, ρ5, ρ6, d0, d1, d2, d3, d4, d5, d6, xyz_apply0, xyz_apply1,
        xyz_apply2, xp, yp, zp, x0, y0, z0, cx, cy, cz]
  have gram (k l : Fin 7) : ⟪X (ρ i0 pr (e ∘ τ) k), X (ρ i0 pr (e ∘ τ) l)⟫ =
      ⟪designArc v k, designArc v l⟫ := by
    obtain ⟨a1, a2, a3⟩ := coord k
    obtain ⟨b1, b2, b3⟩ := coord l
    rw [par, a1, a2, a3, b1, b2, b3, ip]
    linear_combination (designArc v k 1 * designArc v l 1) * hε2
  let σperm : Equiv.Perm (Fin 7) := (Equiv.ofBijective _ (hbij τ)).symm
  have hleft : ∀ k : Fin 7, σperm (ρ i0 pr (e ∘ τ) k) = k := fun k =>
    Equiv.symm_apply_apply (Equiv.ofBijective _ (hbij τ)) k
  have hG : ∀ i j, ⟪X i, X j⟫ =
      ⟪designArc v (σperm i), designArc v (σperm j)⟫ := by
    intro i j
    have hi := Equiv.ofBijective_apply_symm_apply _ (hbij τ) i
    have hj := Equiv.ofBijective_apply_symm_apply _ (hbij τ) j
    rw [← hi, ← hj]
    rw [hleft, hleft]
    exact gram _ _
  obtain ⟨Q, hQ⟩ := gram_align X (fun i => designArc v (σperm i)) hG
  exact ⟨v, hv, Q, σperm, hQ⟩

/-- Standard-pairing closed classification, deriving positive representatives. -/
theorem classify_closed_std {X : Points 7} (hunit : ∀ i, ‖X i‖ = 1)
    {u : E} (hu : ‖u‖ = 1)
    (hpr : ∀ i, X (stdPair i) = reflection u (X i)) (hd : IsDesign2 X) :
    ∃ v, arcRange v ∧ ∃ Q : O, ∃ τ : Equiv.Perm (Fin 7),
      ∀ i, X i = Q (designArc v (τ i)) := by
  have huu := inner_uu hu
  have hp2 := stdPair_invol
  have zp : ∀ i, ⟪X (stdPair i), u⟫ = -⟪X i, u⟫ := fun i => by rw [hpr, refl_inner_u hu]
  have z0 : ⟪X 0, u⟫ = 0 := by
    have h := congrArg (fun x : E => ⟪x, u⟫) (hpr 0)
    rw [stdPair_zero, refl_inner_u hu] at h
    linarith
  -- frame from fixed point
  let f : E := X 0
  have hff : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunit 0]; norm_num
  have hfu : ⟪f, u⟫ = 0 := z0
  have huf : ⟪u, f⟫ = 0 := by rw [real_inner_comm]; exact hfu
  let w : E := cross u f
  have hww : ⟪w, w⟫ = 1 := cross_self u f huu hff huf
  have hwu : ⟪w, u⟫ = 0 := cross_u u f
  have hwf : ⟪w, f⟫ = 0 := cross_f u f
  have hfw : ⟪f, w⟫ = 0 := by rw [real_inner_comm]; exact hwf
  have par := parseval f w u hff hww huu hfw hfu hwu
  -- representative indices 0,1,3,5 give the identity permutation rho
  let e0 : Fin 3 → Fin 7 := ![1, 3, 5]
  have hρ : ∀ i, ρ 0 stdPair e0 i = i := by
    intro i; fin_cases i <;> simp [ρ, e0, stdPair_one, stdPair_three, stdPair_five]
  have hbij0 : Function.Bijective (ρ 0 stdPair e0) := by
    have hinj : Function.Injective (ρ 0 stdPair e0) := fun a b h => by
      rw [hρ a, hρ b] at h; exact h
    exact Finite.injective_iff_bijective.mp hinj
  have xp (i : Fin 7) : ⟪X (stdPair i), f⟫ = ⟪X i, f⟫ := by
    rw [hpr, refl_inner _ _ hfu]
  have yp (i : Fin 7) : ⟪X (stdPair i), w⟫ = ⟪X i, w⟫ := by
    rw [hpr, refl_inner _ _ hwu]
  have x0 : ⟪X 0, f⟫ = 1 := hff
  have y0 : ⟪X 0, w⟫ = 0 := hfw
  have m1 := mean_zero hd f
  have m2 := mean_zero hd w
  have m3 := moment hd f f
  have m4 := moment hd w w
  have m5 := moment hd f w
  rw [resum hbij0 (fun i => ⟪X i, f⟫)] at m1
  rw [resum hbij0 (fun i => ⟪X i, w⟫)] at m2
  rw [resum hbij0 (fun i => ⟪X i, f⟫ * ⟪X i, f⟫)] at m3
  rw [resum hbij0 (fun i => ⟪X i, w⟫ * ⟪X i, w⟫)] at m4
  rw [resum hbij0 (fun i => ⟪X i, f⟫ * ⟪X i, w⟫)] at m5
  simp only [xp, yp, x0, y0, hff, hww, hfw] at m1 m2 m3 m4 m5
  norm_num at m3 m4 m5
  obtain ⟨τ, ε, v, hε, hv, hmatch⟩ := classify_xy (fun j => ⟪X (e0 j), f⟫)
    (fun j => ⟪X (e0 j), w⟫) (by linear_combination (1 / 2 : ℝ) * m1)
    (by linear_combination (1 / 2 : ℝ) * m2) (by linear_combination (1 / 2 : ℝ) * m3)
    (by linear_combination (1 / 2 : ℝ) * m4) (by linear_combination (1 / 2 : ℝ) * m5)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have cx (j : Fin 3) : ⟪X (e0 (τ j)), f⟫ = ax v j := (hmatch j).1
  have cy (j : Fin 3) : ⟪X (e0 (τ j)), w⟫ = ε * ay v j := (hmatch j).2
  -- heights of these three representatives are nonzero
  have hzsq (j : Fin 3) : ⟪X (e0 (τ j)), u⟫ ^ 2 = ah v j ^ 2 := by
    have hn := par (X (e0 (τ j))) (X (e0 (τ j)))
    rw [real_inner_self_eq_norm_sq, hunit, cx, cy] at hn
    have hsq : ⟪X (e0 (τ j)), u⟫ ^ 2 = 1 - ax v j ^ 2 - ay v j ^ 2 := by
      linear_combination (-1 : ℝ) * hn - (ay v j ^ 2) * hε2
    rw [hsq, ← height_sq v j]
  have hzpos (j : Fin 3) : 0 < ⟪X (e0 (τ j)), u⟫ ^ 2 := by
    rw [hzsq j]; exact sq_pos_of_pos (height_pos v j)
  -- choose the positive member in each pair
  let e : Fin 3 → Fin 7 := fun j =>
    if 0 < ⟪X (e0 (τ j)), u⟫ then e0 (τ j) else stdPair (e0 (τ j))
  let pidx : Fin 7 → Fin 3 := fun i =>
    if i = 1 ∨ i = 2 then 0 else if i = 3 ∨ i = 4 then 1 else 2
  have hp0 : ∀ k : Fin 3, pidx (e0 k) = k := by
    intro k; fin_cases k <;> decide
  have hp1 : ∀ k : Fin 3, pidx (stdPair (e0 k)) = k := by
    intro k; fin_cases k <;> decide
  have hcases : ∀ j : Fin 3, e j = e0 (τ j) ∨ e j = stdPair (e0 (τ j)) := by
    intro j; dsimp [e]; split_ifs <;> simp
  have hpidx : ∀ j : Fin 3, pidx (e j) = τ j := by
    intro j
    rcases hcases j with h | h
    · rw [h]; exact hp0 (τ j)
    · rw [h]; exact hp1 (τ j)
  have he_inj : Function.Injective e := by
    intro a b hab
    have h := hpidx a
    rw [hab, hpidx b] at h
    exact τ.injective h.symm
  have hpos : ∀ j, 0 < ⟪X (e j), u⟫ := by
    intro j
    dsimp [e]
    split_ifs with h
    · exact h
    · rw [zp]
      have hne : ⟪X (e0 (τ j)), u⟫ ≠ 0 := by
        intro h0
        have hpz := hzpos j
        rw [h0] at hpz
        norm_num at hpz
      have hlt : ⟪X (e0 (τ j)), u⟫ < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
      linarith
  exact forward_closed hunit hu 0 stdPair e z0 hpr hp2 he_inj hpos hd

end Sphere.Work.M815
