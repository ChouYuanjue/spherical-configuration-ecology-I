import SphereTasks.Part6
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs
open Sphere.Tasks
open scoped Real

namespace M611Work

private lemma pairIdentity (z : ℂ) :
    pentInvariant (Complex.equivRealProd z) = (Complex.normSq z, (z^10).re) := by
  apply Prod.ext
  · simp [pentInvariant, Complex.equivRealProd_apply, Complex.normSq_apply, sq]
  · change tenthHarmonic (z.re,z.im) = (z^10).re
    unfold tenthHarmonic
    rw [show z^10 = ((z*z)*(z*z)*z)*((z*z)*(z*z)*z) by ring]
    simp only [Complex.mul_re, Complex.mul_im]
    ring

private def solutions (a : ℂ) : Set ℂ := {z | z^10 = a}

private lemma rootsFinite (a : ℂ) : (solutions a).Finite := by
  apply (Polynomial.nthRootsFinset 10 a).finite_toSet.subset
  exact fun x hx => (Polynomial.mem_nthRootsFinset (by decide) a).mpr hx

/-- Ten distinct logarithmic lifts, and the degree bound excludes any others. -/
private lemma rootsCard {a : ℂ} (ha : a ≠ 0) : (solutions a).ncard = 10 := by
  classical
  let period := (2 * (Real.pi : ℂ) * Complex.I)
  let r : Fin 10 → ℂ := fun j => Complex.exp ((Complex.log a + j.val * period)/10)
  have hr (i : Fin 10) : r i ∈ solutions a := by
    change (r i)^10 = a
    unfold r
    rw [← Complex.exp_nat_mul, show (↑(10:ℕ) : ℂ) * ((Complex.log a + i.val * period)/10)
        = Complex.log a + i.val * period by push_cast; ring,
      Complex.exp_add, Complex.exp_log ha, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
      one_pow, mul_one]
  have inj : Function.Injective r := by
    intro i j h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have hz : period ≠ 0 := by
      unfold period
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have e : (i.val : ℂ) = j.val + 10 * (k : ℂ) := by
      apply mul_right_cancel₀ hz
      change (Complex.log a + i.val * period)/10 =
        (Complex.log a + j.val * period)/10 + k * period at hk
      linear_combination 10 * hk
    have e' : (i.val : ℤ) = j.val + 10 * k := by exact_mod_cast e
    omega
  apply le_antisymm
  · have hle : solutions a ⊆ ↑(Polynomial.nthRootsFinset 10 a) :=
      fun _ h => (Polynomial.mem_nthRootsFinset (by decide) a).mpr h
    apply (Set.ncard_le_ncard hle).trans
    rw [Set.ncard_coe_finset, Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  · have hs : r '' Set.univ ⊆ solutions a := by
      rintro _ ⟨i,_,rfl⟩
      exact hr i
    have le := Set.ncard_le_ncard hs (rootsFinite a)
    rw [Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at le
    exact le

private lemma polarIdentity (r φ : ℝ) :
    pentInvariant (r*Real.cos φ,r*Real.sin φ) = (r^2,r^10*Real.cos (10*φ)) := by
  let z := (r : ℂ) * Complex.exp ((φ : ℂ)*Complex.I)
  have hz : Complex.equivRealProd z = (r*Real.cos φ,r*Real.sin φ) := by
    simp [z, Complex.equivRealProd_apply, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  rw [← hz, pairIdentity, mul_pow, ← Complex.exp_nat_mul]
  have hp : (↑(10:ℕ) : ℂ) * ((φ : ℂ)*Complex.I) = ((10*φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hp, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have zr : z.re = r * Real.cos φ := congrArg Prod.fst hz
  have zi : z.im = r * Real.sin φ := congrArg Prod.snd hz
  rw [Complex.normSq_apply, zr, zi]
  congr 1
  nlinarith only [congrArg (fun t => r^2*t) (Real.sin_sq_add_cos_sq φ)]

private lemma rootFibre {s v : ℝ} (hs : 0 ≤ s) (hv : |v| ≤ s^5) :
    {z : ℂ | pentInvariant (Complex.equivRealProd z) = (s,v)} =
      solutions ⟨v,Real.sqrt (s^10-v^2)⟩ ∪ solutions ⟨v,-Real.sqrt (s^10-v^2)⟩ := by
  have hv2 : v^2 ≤ s^10 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rwa [sq_abs, ← pow_mul] at h
  let t := Real.sqrt (s^10-v^2)
  have ht : t^2 = s^10-v^2 := Real.sq_sqrt (sub_nonneg.mpr hv2)
  ext z
  have hr : Complex.normSq z ^ 10 = (z^10).re^2 + (z^10).im^2 := by
    rw [← map_pow, Complex.normSq_apply, sq, sq]
  change pentInvariant (Complex.equivRealProd z) = (s,v) ↔
    z^10 = (⟨v,t⟩ : ℂ) ∨ z^10 = (⟨v,-t⟩ : ℂ)
  rw [pairIdentity, Prod.mk.injEq]
  constructor
  · rintro ⟨h1,h2⟩
    rw [h1, h2] at hr
    have ht' : (z^10).im^2 = t^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht' with e | e
    · exact Or.inl (Complex.ext h2 e)
    · exact Or.inr (Complex.ext h2 e)
  · intro h
    have h1 : (z^10).re = v := by rcases h with e|e <;> rw [e]
    have h2 : (z^10).im^2 = t^2 := by rcases h with e|e <;> simp only [e, neg_sq]
    rw [h1, h2, ht] at hr
    exact ⟨(pow_left_inj₀ (Complex.normSq_nonneg _) hs (by decide : (10:ℕ) ≠ 0)).mp
      (by linarith only [hr]), h1⟩

private lemma fibreCard (s v : ℝ) (hs : 0 < s) (hv : |v| ≤ s^5) :
    {z | pentInvariant z = (s,v)}.ncard = if |v| = s^5 then 10 else 20 := by
  let t := Real.sqrt (s^10 - v^2)
  let a : ℂ := ⟨v,t⟩
  let b : ℂ := ⟨v,-t⟩
  have hv2 : v^2 ≤ s^10 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rwa [sq_abs, ← pow_mul] at h
  have ht : t^2 = s^10-v^2 := Real.sq_sqrt (sub_nonneg.mpr hv2)
  have hne (u : ℝ) (hu : u^2 = t^2) : (⟨v,u⟩ : ℂ) ≠ 0 := by
    intro h
    have hv0 : v = 0 := congrArg Complex.re h
    have hu0 : u = 0 := congrArg Complex.im h
    have hp : 0 < s^10 := by positivity
    nlinarith
  have ha := rootsCard (hne t rfl)
  have hb := rootsCard (hne (-t) (neg_sq t))
  have him : {z | pentInvariant z = (s,v)} =
      Complex.equivRealProd '' {z : ℂ | pentInvariant (Complex.equivRealProd z) = (s,v)} := by
    ext z
    constructor
    · intro h
      exact ⟨Complex.equivRealProd.symm z, by simpa using h, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
  rw [him, Set.ncard_image_of_injective _ Complex.equivRealProd.injective, rootFibre hs.le hv]
  change (solutions a ∪ solutions b).ncard = _
  split_ifs with h
  · have hvq := congrArg (fun x : ℝ => x^2) h
    change |v|^2 = (s^5)^2 at hvq
    rw [sq_abs, ← pow_mul] at hvq
    have ht0 : t = 0 := by unfold t; rw [hvq, sub_self, Real.sqrt_zero]
    have he : a = b := by unfold a b; rw [ht0, neg_zero]
    rw [he, Set.union_self]
    exact hb
  · have hne' : a ≠ b := by
      intro e
      have he : t = -t := congrArg Complex.im e
      have h0 : t = 0 := by linarith
      apply h
      apply (pow_left_inj₀ (abs_nonneg _) (pow_nonneg hs.le 5) (by decide : (2:ℕ) ≠ 0)).mp
      rw [sq_abs, ← pow_mul]
      rw [h0] at ht
      change v^2 = s^10
      nlinarith
    have dis : Disjoint (solutions a) (solutions b) :=
      Set.disjoint_left.mpr (fun z ha hb => hne' (Eq.trans (Eq.symm ha) hb))
    rw [Set.ncard_union_eq dis (rootsFinite _) (rootsFinite _), ha, hb]

end M611Work
open M611Work

theorem verifiedM611 : M611 := by
  refine ⟨?_,polarIdentity, fibreCard⟩
  intro s v
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := Complex.equivRealProd.surjective z
    rw [pairIdentity, Prod.mk.injEq] at hz
    rw [← hz.1, ← hz.2]
    refine ⟨Complex.normSq_nonneg x, ?_⟩
    have hsq : |(x^10).re| ^ 2 ≤ (Complex.normSq x ^ 5)^2 := by
      rw [sq_abs, ← pow_mul, ← map_pow, Complex.normSq_apply]
      nlinarith [sq_nonneg ((x^10).im)]
    exact le_of_sq_le_sq hsq (pow_nonneg (Complex.normSq_nonneg x) _)
  · rintro ⟨hs,hv⟩
    rcases hs.eq_or_lt with e | e
    · subst s
      have hz : v = 0 := abs_nonpos_iff.mp (by simpa using hv)
      subst v
      exact ⟨(0,0), by norm_num [pentInvariant,tenthHarmonic]⟩
    · by_contra he
      have empty : {z | pentInvariant z = (s,v)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun z h => he ⟨z,h⟩)
      have hc := fibreCard s v e hv
      rw [empty, Set.ncard_empty] at hc
      split_ifs at hc

end Sphere.Proofs
