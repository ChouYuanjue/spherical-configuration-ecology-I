import SphereTasks.Part4
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
open scoped BigOperators
open Sphere.Tasks

namespace Sphere.Proofs
open Sphere.Tasks

/-! ### Auxiliary lemmas -/

lemma iteratedDeriv_prod_linear {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (x : ℝ) :
    iteratedDeriv s.card (fun t : ℝ => ∏ i ∈ s, (t - a i)) x = (s.card.factorial : ℝ) := by
  classical
  have hfun : (fun t : ℝ => ∏ i ∈ s, (t - a i)) =
      fun t : ℝ => ∑ T ∈ s.powerset, ((-1 : ℝ) ^ T.card * (∏ i ∈ T, a i)) * t ^ (s.card - T.card) := by
    funext t
    rw [Finset.prod_sub]
    apply Finset.sum_congr rfl
    intro T hT
    have hcard : (s \ T).card = s.card - T.card := by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
    rw [Finset.prod_const, hcard]
    ring
  rw [hfun]
  have hdiff : ∀ T ∈ s.powerset,
      ContDiffAt ℝ (s.card : ℕ) (fun t : ℝ => ((-1 : ℝ) ^ T.card * (∏ i ∈ T, a i)) * t ^ (s.card - T.card)) x := by
    intro T hT
    fun_prop
  rw [iteratedDeriv_fun_sum hdiff]
  have hterm : ∀ T ∈ s.powerset,
      iteratedDeriv s.card (fun t : ℝ => ((-1 : ℝ) ^ T.card * (∏ i ∈ T, a i)) * t ^ (s.card - T.card)) x
        = if T = ∅ then (s.card.factorial : ℝ) else 0 := by
    intro T hT
    rw [iteratedDeriv_const_mul_field]
    have hpow : iteratedDeriv s.card (fun t : ℝ => t ^ (s.card - T.card)) x
        = (s.card - T.card).descFactorial s.card * x ^ (s.card - T.card - s.card) := by
      simp
    rw [hpow]
    by_cases hTempty : T = ∅
    · subst T
      simp [Nat.descFactorial_self]
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTempty
      have hcardlt : s.card - T.card < s.card := by
        have hpos : 0 < T.card := Finset.card_pos.mpr hTne
        have hle : T.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        omega
      have hzero : (s.card - T.card).descFactorial s.card = 0 := by
        rw [Nat.descFactorial_eq_zero_iff_lt]
        exact hcardlt
      simp [hTempty, hzero]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_ite_eq' s.powerset ∅]
  simp

lemma iterated_rolle_aux (n : ℕ) :
    ∀ (f : ℝ → ℝ) (a : Fin (n+1) → ℝ),
      ContDiff ℝ n f → StrictMono a → (∀ i, f (a i) = 0) →
      ∃ ξ ∈ Set.Icc (a ⟨0, Nat.succ_pos n⟩) (a ⟨n, Nat.lt_succ_self n⟩),
        iteratedDeriv n f ξ = 0 := by
  induction n with
  | zero =>
      intro f a hf hmono hroot
      refine ⟨a ⟨0, Nat.succ_pos 0⟩, ?_, ?_⟩
      · simp
      · simpa using hroot ⟨0, Nat.succ_pos 0⟩
  | succ n ih =>
      intro f a hf hmono hroot
      classical
      have hex : ∀ i : Fin (n+1),
          ∃ c ∈ Set.Ioo (a i.castSucc) (a i.succ), deriv f c = 0 := by
        intro i
        have hlt : a i.castSucc < a i.succ := hmono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
        exact exists_deriv_eq_zero hlt hf.continuous.continuousOn
          (by rw [hroot i.castSucc, hroot i.succ])
      let b : Fin (n+1) → ℝ := fun i => (hex i).choose
      have hb_mem : ∀ i, b i ∈ Set.Ioo (a i.castSucc) (a i.succ) := by
        intro i; exact (hex i).choose_spec.1
      have hb_root : ∀ i, deriv f (b i) = 0 := by
        intro i; exact (hex i).choose_spec.2
      have hb_mono : StrictMono b := by
        intro i j hij
        have h1 : b i < a i.succ := (hb_mem i).2
        have h2 : a i.succ ≤ a j.castSucc := by
          apply hmono.monotone
          change (i.val + 1) ≤ j.val
          exact Nat.succ_le_of_lt hij
        have h3 : a j.castSucc < b j := (hb_mem j).1
        linarith
      have hgC : ContDiff ℝ n (deriv f) := by
        simpa using hf.deriv'
      obtain ⟨ξ, hξmem, hξderiv⟩ := ih (deriv f) b hgC hb_mono hb_root
      refine ⟨ξ, ?_, ?_⟩
      · constructor
        · have hbase : a (⟨0, Nat.succ_pos (n+1)⟩ : Fin (n+2)) < b ⟨0, Nat.succ_pos n⟩ := by
            have := (hb_mem ⟨0, Nat.succ_pos n⟩).1
            simpa using this
          exact le_of_lt (lt_of_lt_of_le hbase hξmem.1)
        · have hlast : b ⟨n, Nat.lt_succ_self n⟩ < a ⟨n+1, Nat.succ_lt_succ (Nat.lt_succ_self n)⟩ := by
            have := (hb_mem ⟨n, Nat.lt_succ_self n⟩).2
            simpa using this
          exact le_of_lt (lt_of_le_of_lt hξmem.2 hlast)
      · rw [iteratedDeriv_succ']
        exact hξderiv

noncomputable def lagDen {m : ℕ} (y : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (y i - y j)

noncomputable def lagBasis {m : ℕ} (y : Fin (m+1) → ℝ) (i : Fin (m+1)) (t : ℝ) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, (t - y j)) / lagDen y i

noncomputable def lagInterp {m : ℕ} (y : Fin (m+1) → ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w (y i) * lagBasis y i t

lemma lagDen_ne_zero {m : ℕ} {y : Fin (m+1) → ℝ} (hy : Function.Injective y) (i : Fin (m+1)) :
    lagDen y i ≠ 0 := by
  unfold lagDen
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
  exact sub_ne_zero.mpr (fun h => hjne (hy h).symm)

lemma lagBasis_eval_self {m : ℕ} {y : Fin (m+1) → ℝ} (hy : Function.Injective y) (i : Fin (m+1)) :
    lagBasis y i (y i) = 1 := by
  unfold lagBasis
  have : (∏ j ∈ Finset.univ.erase i, (y i - y j)) = lagDen y i := rfl
  rw [this, div_self (lagDen_ne_zero hy i)]

lemma lagBasis_eval_of_ne {m : ℕ} (y : Fin (m+1) → ℝ) {i k : Fin (m+1)} (hik : i ≠ k) :
    lagBasis y i (y k) = 0 := by
  unfold lagBasis
  have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  have hzero : (∏ j ∈ Finset.univ.erase i, (y k - y j)) = 0 :=
    Finset.prod_eq_zero hmem (sub_self (y k))
  rw [hzero, zero_div]

lemma lagInterp_eval_nodes {m : ℕ} {y : Fin (m+1) → ℝ} {w : ℝ → ℝ} (hy : Function.Injective y) (k : Fin (m+1)) :
    lagInterp y w (y k) = w (y k) := by
  unfold lagInterp
  rw [Finset.sum_eq_single k]
  · rw [lagBasis_eval_self hy k, mul_one]
  · intro i hi hik
    rw [lagBasis_eval_of_ne y hik, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

lemma contDiff_prod_linear {m : ℕ} (y : Fin (m+1) → ℝ) (s : Finset (Fin (m+1))) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ => ∏ j ∈ s, (t - y j)) := by
  exact contDiff_prod (fun j hj => contDiff_id.sub contDiff_const)

lemma lagInterp_contDiff {m : ℕ} (y : Fin (m+1) → ℝ) (w : ℝ → ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ => lagInterp y w t) := by
  unfold lagInterp
  refine ContDiff.sum (fun i hi => ?_)
  refine contDiff_const.mul ?_
  unfold lagBasis
  exact (contDiff_prod_linear y (Finset.univ.erase i) n).div_const (lagDen y i)

lemma iteratedDeriv_lagBasis {m : ℕ} (y : Fin (m+1) → ℝ) (i : Fin (m+1)) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ => lagBasis y i t) x = (m.factorial : ℝ) / lagDen y i := by
  unfold lagBasis
  rw [iteratedDeriv_div_const]
  have hcard : (Finset.univ.erase i).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have := iteratedDeriv_prod_linear (Finset.univ.erase i) y x
  rw [hcard] at this
  rw [this]

lemma iteratedDeriv_lagInterp {m : ℕ} (y : Fin (m+1) → ℝ) (w : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ => lagInterp y w t) x = (m.factorial : ℝ) * dividedSum y w := by
  unfold lagInterp dividedSum
  rw [iteratedDeriv_fun_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_lagBasis]
    unfold lagDen
    ring
  · intro i hi
    refine ContDiff.contDiffAt ?_
    refine contDiff_const.mul ?_
    unfold lagBasis
    exact (contDiff_prod_linear y (Finset.univ.erase i) m).div_const (lagDen y i)

/-! ### Part 1: mean value theorem for divided differences -/

lemma dividedSum_mean_value (m : ℕ) (x : ℝ → Fin (m+1) → ℝ) (s l u : ℝ) (w : ℝ → ℝ)
    (hx : Function.Injective (x s)) (hmem : ∀ i, x s i ∈ Set.Icc l u)
    (hw : ContDiff ℝ (m+1 : ℕ) w) :
    ∃ ξ ∈ Set.Icc l u,
      dividedSum (x s) w = iteratedDeriv m w ξ / (m.factorial : ℝ) := by
  classical
  let y : Fin (m+1) → ℝ := x s
  let S : Finset ℝ := Finset.univ.image y
  have hS : S.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hx]
    simp
  let a : Fin (m+1) → ℝ := fun i => S.orderEmbOfFin hS i
  have ha_mono : StrictMono a := (S.orderEmbOfFin hS).strictMono
  have ha_mem : ∀ i, a i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS i
  let R : ℝ → ℝ := fun t => w t - lagInterp y w t
  have hR_cont : ContDiff ℝ m R := by
    have hwm : ContDiff ℝ (m : ℕ) w := by
      apply hw.of_le
      exact_mod_cast Nat.le_succ m
    have hlag : ContDiff ℝ m (fun t : ℝ => lagInterp y w t) := lagInterp_contDiff y w m
    simpa [R] using hwm.sub hlag
  have hR_root : ∀ i, R (a i) = 0 := by
    intro i
    have hi : a i ∈ S := ha_mem i
    rcases Finset.mem_image.mp hi with ⟨k, hk, hky⟩
    unfold R
    rw [← hky, lagInterp_eval_nodes hx k]
    ring
  obtain ⟨ξ, hξI, hξderiv⟩ := iterated_rolle_aux m R a hR_cont ha_mono hR_root
  have hξ_lu : ξ ∈ Set.Icc l u := by
    have hm0 : a ⟨0, Nat.succ_pos m⟩ ∈ Set.Icc l u := by
      rcases Finset.mem_image.mp (ha_mem ⟨0, Nat.succ_pos m⟩) with ⟨k, hk, hky⟩
      rw [← hky]
      exact hmem k
    have hml : a ⟨m, Nat.lt_succ_self m⟩ ∈ Set.Icc l u := by
      rcases Finset.mem_image.mp (ha_mem ⟨m, Nat.lt_succ_self m⟩) with ⟨k, hk, hky⟩
      rw [← hky]
      exact hmem k
    exact ⟨le_trans hm0.1 hξI.1, le_trans hξI.2 hml.2⟩
  refine ⟨ξ, hξ_lu, ?_⟩
  have hlag_cont : ContDiff ℝ m (fun t : ℝ => lagInterp y w t) := lagInterp_contDiff y w m
  have hwm : ContDiff ℝ (m : ℕ) w := by
    apply hw.of_le
    exact_mod_cast Nat.le_succ m
  have hsub : iteratedDeriv m R ξ = iteratedDeriv m w ξ - iteratedDeriv m (fun t : ℝ => lagInterp y w t) ξ := by
    unfold R
    exact iteratedDeriv_sub hwm.contDiffAt hlag_cont.contDiffAt
  have hlin : iteratedDeriv m w ξ = (m.factorial : ℝ) * dividedSum y w := by
    have := hξderiv
    rw [hsub] at this
    rw [iteratedDeriv_lagInterp] at this
    linarith
  have hfac : (m.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  change dividedSum y w = iteratedDeriv m w ξ / (m.factorial : ℝ)
  rw [hlin, mul_div_cancel_left₀ _ hfac]

/-! ### Part 2: derivative of the moving-root sum -/

lemma hasDerivAt_movingPoly {m : ℕ} (x : ℝ → Fin (m+1) → ℝ) (s t : ℝ)
    (hx : ∀ i, DifferentiableAt ℝ (fun r => x r i) s) :
    HasDerivAt (fun r => movingPoly x r t)
      (∑ i, (∏ j ∈ Finset.univ.erase i, (t - x s j)) * (-deriv (fun r => x r i) s)) s := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i r => t - x r i)
      (f' := fun i => -deriv (fun r => x r i) s)
      (fun i hi => (hx i).hasDerivAt.const_sub t)
  simpa [movingPoly, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h

lemma deriv_movingPoly_at_node {m : ℕ} (x : ℝ → Fin (m+1) → ℝ) (s : ℝ)
    (hx : ∀ i, DifferentiableAt ℝ (fun r => x r i) s) (j : Fin (m+1)) :
    deriv (fun r => movingPoly x r (x s j)) s =
      - deriv (fun r => x r j) s * lagDen (x s) j := by
  rw [(hasDerivAt_movingPoly x s (x s j) hx).deriv]
  unfold lagDen
  rw [Finset.sum_eq_single j]
  · ring
  · intro i hi hij
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hzero : (∏ k ∈ Finset.univ.erase i, (x s j - x s k)) = 0 :=
      Finset.prod_eq_zero hmem (sub_self (x s j))
    rw [hzero]
    ring
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma dividedSum_deriv_formula (m : ℕ) (x : ℝ → Fin (m+1) → ℝ) (s : ℝ) (w : ℝ → ℝ)
    (hx : Function.Injective (x s))
    (hxd : ∀ i, DifferentiableAt ℝ (fun r => x r i) s) :
    dividedSum (x s) (fun t => deriv w t * deriv (fun r => movingPoly x r t) s) =
      - ∑ j, deriv w (x s j) * deriv (fun r => x r j) s := by
  classical
  let y : Fin (m+1) → ℝ := x s
  have hterm : ∀ j : Fin (m+1),
      (deriv w (y j) * deriv (fun r => movingPoly x r (y j)) s) / lagDen y j =
        - (deriv w (y j) * deriv (fun r => x r j) s) := by
    intro j
    have hmp := deriv_movingPoly_at_node x s hxd j
    have hden : lagDen y j ≠ 0 := lagDen_ne_zero hx j
    change (deriv w (y j) * deriv (fun r => movingPoly x r (y j)) s) / lagDen y j = _
    rw [hmp]
    change (deriv w (y j) * (-deriv (fun r => x r j) s * lagDen y j)) / lagDen y j = _
    field_simp [hden]
  have hsum : dividedSum y (fun t => deriv w t * deriv (fun r => movingPoly x r t) s) =
      ∑ j, (deriv w (y j) * deriv (fun r => movingPoly x r (y j)) s) / lagDen y j := rfl
  rw [hsum, Finset.sum_congr rfl (fun j hj => hterm j)]
  rw [Finset.sum_neg_distrib]

lemma deriv_sum_roots (m : ℕ) (x : ℝ → Fin (m+1) → ℝ) (s : ℝ) (w : ℝ → ℝ)
    (hxd : ∀ i, DifferentiableAt ℝ (fun r => x r i) s)
    (hw : ContDiff ℝ (m+1 : ℕ) w) :
    HasDerivAt (fun r => ∑ i, w (x r i))
      (∑ i, deriv w (x s i) * deriv (fun r => x r i) s) s := by
  have hw_diff : Differentiable ℝ w := by
    apply hw.differentiable
    simp
  have hcomp : ∀ i : Fin (m+1),
      HasDerivAt (fun r => w (x r i)) (deriv w (x s i) * deriv (fun r => x r i) s) s := by
    intro i
    have h2 : HasDerivAt w (deriv w (x s i)) (x s i) := (hw_diff (x s i)).hasDerivAt
    have h1 : HasDerivAt (fun r => x r i) (deriv (fun r => x r i) s) s := (hxd i).hasDerivAt
    simpa [Function.comp_def] using h2.comp s h1
  simpa using (HasDerivAt.fun_sum (u := Finset.univ) (fun i hi => hcomp i))

/-! ### Main theorem -/

theorem verifiedM406 : M406 := by
  intro m x s l u w hxinj hxmem hxdiff hw
  constructor
  · exact dividedSum_mean_value m x s l u w hxinj hxmem hw
  · have h1 := deriv_sum_roots m x s w hxdiff hw
    have h2 := dividedSum_deriv_formula m x s w hxinj hxdiff
    rw [h2]
    simpa using h1

end Sphere.Proofs
