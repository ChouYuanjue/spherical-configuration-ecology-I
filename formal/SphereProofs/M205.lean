import SphereTasks.Part2
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Filter Set
open scoped Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M205Aux

def D (u : ℝ) (g : ℝ → ℝ) (x : ℝ) := deriv g x - u * g x

def Smooth (g : ℝ → ℝ) (A : Set ℝ) :=
  ∀ k : ℕ, ∀ x ∈ A, DifferentiableAt ℝ (iteratedDeriv k g) x

def Van (g : ℝ → ℝ) (x : ℝ) (r : ℕ) := ∀ j < r, iteratedDeriv j g x = 0

variable {A B : Set ℝ} {g : ℝ → ℝ} {b x u : ℝ} {m r : ℕ}

lemma Smooth.diffAt (hg : Smooth g A) (hx : x ∈ A) : DifferentiableAt ℝ g x := by
  simpa only [iteratedDeriv_zero] using hg 0 x hx

lemma Smooth.mono (hg : Smooth g A) (hs : B ⊆ A) : Smooth g B :=
  fun k y hy => hg k y (hs hy)

lemma jet (ho : IsOpen A) (hg : Smooth g A) (u : ℝ) (k : ℕ) (hx : x ∈ A) :
    iteratedDeriv k (D u g) x = iteratedDeriv (k+1) g x - u * iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => simp [D]
  | succ k ih =>
    have he : iteratedDeriv k (D u g) =ᶠ[𝓝 x]
        fun y => iteratedDeriv (k+1) g y - u * iteratedDeriv k g y :=
      Filter.eventually_of_mem (ho.mem_nhds hx) fun _ h => ih h
    rw [iteratedDeriv_succ, he.deriv_eq,
      deriv_fun_sub (hg _ _ hx) ((hg _ _ hx).const_mul _),deriv_const_mul _ (hg _ _ hx)]
    simp only [iteratedDeriv_succ]

lemma Smooth.step (hg : Smooth g A) (ho : IsOpen A) (u : ℝ) : Smooth (D u g) A := by
  intro k x hx
  have he : iteratedDeriv k (D u g) =ᶠ[𝓝 x]
      fun y => iteratedDeriv (k+1) g y - u * iteratedDeriv k g y :=
    Filter.eventually_of_mem (ho.mem_nhds hx) fun _ h => jet ho hg u k h
  exact he.differentiableAt_iff.mpr ((hg _ _ hx).sub ((hg _ _ hx).const_mul _))

lemma Van.step (h : Van g x r) (ho : IsOpen A) (hg : Smooth g A) (hx : x ∈ A) :
    Van (D u g) x (r-1) := by
  intro j hj
  rw [jet ho hg u j hx, h (j+1) (by omega), h j (by omega),mul_zero,sub_zero]

lemma Van.root (h : Van g x r) (hr : 0 < r) : g x = 0 := by
  simpa only [iteratedDeriv_zero] using h 0 hr

lemma restrict_bound (h : ZeroBound g A m) (hs : B ⊆ A) : ZeroBound g B m := by
  intro k t r ht hr
  exact h k t r ht fun i => ⟨hs (hr i).1,(hr i).2⟩

/-- Charge a known multiplicity at the last point against the available budget. -/
lemma spend (h : ZeroBound g (Iic x) m) (hv : Van g x r) :
    r ≤ m ∧ ZeroBound g (Iio x) (m-r) := by
  by_cases hr : r = 0
  · subst r
    exact ⟨Nat.zero_le _,restrict_bound h Iio_subset_Iic_self⟩
  have hpos := Nat.pos_of_ne_zero hr
  constructor
  · have h1 := h 1 (fun _ => x) (fun _ => r) (Function.injective_of_subsingleton _)
      (fun _ => ⟨mem_Iic.mpr le_rfl,hpos,hv⟩)
    simpa using h1
  intro k t p ht hp
  have hne : x ∉ Set.range t := by
    rintro ⟨i,rfl⟩
    exact lt_irrefl (t i) (show t i < t i from (hp i).1)
  have hinj := Fin.cons_injective_iff.mpr ⟨hne,ht⟩
  have hsum := h (k+1) (Fin.cons x t) (Fin.cons r p) hinj (by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨mem_Iic.mpr le_rfl,hpos,hv⟩
    | succ i => exact ⟨Iio_subset_Iic_self (hp i).1,(hp i).2⟩)
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.cons_succ,Fin.cons_zero] at hsum
  omega

def weight (u : ℝ) (g : ℝ → ℝ) (t : ℝ) := Real.exp (-u*t) * g t

lemma weight_deriv (u : ℝ) (h : DifferentiableAt ℝ g x) :
    HasDerivAt (weight u g) (Real.exp (-u*x) * D u g x) x := by
  have hd : HasDerivAt (fun t => -u*t) (-u) x := by
    simpa using (hasDerivAt_id' x).const_mul (-u)
  unfold weight D
  convert hd.exp.mul h.hasDerivAt using 1
  ring

lemma between (u : ℝ) (h : x < b) (hg : Smooth g (Iio b))
    (hc : ContinuousWithinAt g (Iic b) b) (hx : g x = 0) (hb : g b = 0) :
    ∃ z ∈ Ioo x b, D u g z = 0 := by
  have hcont : ContinuousOn g (Icc x b) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact hc.mono (fun _ hy => hy.2)
    · exact (hg.diffAt hlt).continuousAt.continuousWithinAt
  have hw : ContinuousOn (weight u g) (Icc x b) :=
    (show Continuous (fun t : ℝ => Real.exp (-u*t)) by fun_prop).continuousOn.mul hcont
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero
    (f' := fun t => Real.exp (-u*t) * D u g t)
    h hw (by simp [weight,hx,hb]) (fun t ht => weight_deriv u (hg.diffAt ht.2))
  exact ⟨z,hz,(mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)⟩

lemma positive_after (hg : Smooth g Set.univ) (hx : g x = 0)
    (hp : ∀ z, x < z → 0 < D u g z) (t : ℝ) (ht : x < t) : 0 < g t := by
  have hc : Continuous (weight u g) :=
    continuous_iff_continuousAt.mpr fun z => (weight_deriv u (hg.diffAt (mem_univ z))).continuousAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (weight u g)
    (fun y => Real.exp (-u*y) * D u g y) ht hc.continuousOn
    (fun y _ => weight_deriv u (hg.diffAt (mem_univ y)))
  have hne := (sub_pos.mpr ht).ne'
  have h : 0 < weight u g t - weight u g x := by
    rw [← (eq_div_iff hne).mp he]
    exact mul_pos (mul_pos (Real.exp_pos _) (hp z hz.1)) (sub_pos.mpr ht)
  simp only [weight,hx,mul_zero,sub_zero] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

/-- An extra root at the right endpoint pays for the last Rolle interval.
    It need only be continuous there. We peel the given finite list from the right. -/
lemma before {k : ℕ} {t : Fin k → ℝ} {p : Fin k → ℕ}
    (ht : Function.Injective t) (S : Finset (Fin k)) (hg : Smooth g (Iio b))
    (hc : ContinuousWithinAt g (Iic b) b) (hb : g b = 0)
    (h : ZeroBound (D u g) (Iio b) m)
    (hp : ∀ i ∈ S, t i < b ∧ 0 < p i ∧ Van g (t i) (p i)) :
    ∑ i ∈ S, p i ≤ m := by
  induction S using Finset.strongInductionOn generalizing b m with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨j,hj,hm⟩ := S.exists_max_image t hne
    obtain ⟨hlt,hr,hv⟩ := hp j hj
    have hx := hv.root hr
    obtain ⟨z,hz,hz0⟩ := between u hlt hg hc hx hb
    have hvz : Van (D u g) z 1 := by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa only [iteratedDeriv_zero] using hz0
    obtain ⟨hm₁,h₁⟩ := spend (restrict_bound h (Iic_subset_Iio.mpr hz.2)) hvz
    obtain ⟨hm₂,h₂⟩ := spend (restrict_bound h₁ (Iic_subset_Iio.mpr hz.1))
      (hv.step isOpen_Iio hg hlt)
    have hrest := ih (S.erase j) (Finset.erase_ssubset hj)
      (hg.mono (Iio_subset_Iio hlt.le)) (hg.diffAt hlt).continuousAt.continuousWithinAt
      hx h₂ (by
        intro i hi
        obtain ⟨hne',hi'⟩ := Finset.mem_erase.mp hi
        exact ⟨(hm i hi').lt_of_ne (ht.ne hne'),(hp i hi').2⟩)
    rw [← Finset.sum_erase_add _ _ hj]
    omega

/-- Without an endpoint root there is one extra unit of multiplicity available. -/
lemma count {k : ℕ} {t : Fin k → ℝ} {p : Fin k → ℕ}
    (ht : Function.Injective t) (ho : IsOpen A) (hg : Smooth g A)
    (hl : ∀ x ∈ A, Iio x ⊆ A)
    (hp : ∀ i, t i ∈ A ∧ 0 < p i ∧ Van g (t i) (p i))
    (hb : ∀ j, ZeroBound (D u g) (Iic (t j)) m) :
    ∑ i, p i ≤ m+1 := by
  rcases (Finset.univ : Finset (Fin k)).eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  obtain ⟨j,hj,hm⟩ := Finset.univ.exists_max_image t hne
  obtain ⟨hx,hr,hv⟩ := hp j
  obtain ⟨hcost,hafter⟩ := spend (hb j) (hv.step ho hg hx)
  have hs := before (p := p) ht (Finset.univ.erase j) (hg.mono (hl _ hx))
    (hg.diffAt hx).continuousAt.continuousWithinAt (hv.root hr) hafter (by
      intro i hi
      obtain ⟨hne',hi'⟩ := Finset.mem_erase.mp hi
      exact ⟨(hm i hi').lt_of_ne (ht.ne hne'),(hp i).2⟩)
  rw [← Finset.sum_erase_add _ _ hj]
  omega

lemma positive_no_roots (h : ∀ x ∈ A, 0 < g x) : ZeroBound g A 0 := by
  intro k t p _ hp
  have he : ∀ i, p i = 0 := by
    intro i
    have hv : Van g (t i) (p i) := (hp i).2.2
    exact False.elim ((h _ (hp i).1).ne' (hv.root (hp i).2.1))
  simp [he]

lemma whole (a : List ℝ) (hg : Smooth g univ) (h : ∀ t, 0 < diffFactors a g t) :
    ZeroBound g univ a.length ∧
    (∀ b : ℝ, 0 < a.length → ¬ ZeroBound g (Iic b) (a.length-1) →
      ∀ t, b < t → 0 < g t) := by
  induction a generalizing g with
  | nil =>
    exact ⟨positive_no_roots (fun t _ => h t),fun _ h0 => False.elim (by simp at h0)⟩
  | cons u a ih =>
    obtain ⟨hfull,hsgn⟩ := ih (hg.step isOpen_univ u) h
    constructor
    · intro k t p ht hp
      exact count ht isOpen_univ hg (fun _ _ => subset_univ _) hp
        (fun _ => restrict_bound hfull (subset_univ _))
    · intro b _ hn
      rw [List.length_cons,Nat.add_sub_cancel] at hn
      unfold ZeroBound at hn
      push Not at hn
      obtain ⟨k,x,p,hx,hp,hs⟩ := hn
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
        by_contra! he
        rw [he] at hs
        simp at hs
      have hpos : ∃ j, ∀ z, x j < z → 0 < D u g z := by
        by_cases hlen : a.length = 0
        · obtain ⟨j,_⟩ := hne
          have he := List.length_eq_zero_iff.mp hlen
          subst a
          exact ⟨j,fun z _ => h z⟩
        have hfail : ∃ j, ¬ ZeroBound (D u g) (Iic (x j)) (a.length-1) := by
          by_contra! hb
          have hc := count (p := p) hx isOpen_univ hg (fun _ _ => subset_univ _)
            (fun i => ⟨mem_univ _,(hp i).2⟩) hb
          omega
        obtain ⟨j,hj⟩ := hfail
        exact ⟨j,hsgn _ (Nat.pos_of_ne_zero hlen) hj⟩
      obtain ⟨j,hj⟩ := hpos
      have hv : Van g (x j) (p j) := (hp j).2.2
      exact fun t ht => positive_after hg (hv.root (hp j).2.1) hj t
        (lt_of_le_of_lt (hp j).1 ht)

lemma half (a : List ℝ) (hg : Smooth g (Iio b))
    (hc : ContinuousWithinAt g (Iic b) b) (h : ∀ t < b, 0 < diffFactors a g t) :
    ZeroBound g (Iio b) (if g b = 0 then a.length-1 else a.length) := by
  induction a generalizing g b with
  | nil =>
    simpa using positive_no_roots (g := g) (A := Iio b) (fun t ht => h t ht)
  | cons u a ih =>
    have hd := hg.step isOpen_Iio u
    have hbound : ZeroBound (D u g) (Iio b) a.length := by
      intro k x p hx hp
      by_cases hne : (Finset.univ : Finset (Fin k)).Nonempty
      · obtain ⟨j,hj,hm⟩ := Finset.univ.exists_max_image x hne
        obtain ⟨c,hxc,hcb⟩ := exists_between (show x j < b from (hp j).1)
        have hz := ih (b := c) (hd.mono (Iio_subset_Iio hcb.le))
          (hd.diffAt hcb).continuousAt.continuousWithinAt (fun t ht => h t (ht.trans hcb))
        have hsum := hz k x p hx fun i => ⟨(hm i (Finset.mem_univ _)).trans_lt hxc,(hp i).2⟩
        exact hsum.trans (by split <;> omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    rw [List.length_cons]
    split
    · next hb =>
      rw [Nat.add_sub_cancel]
      intro k x p hx hp
      exact before hx Finset.univ hg hc hb hbound (fun i _ => hp i)
    · intro k x p hx hp
      exact count hx isOpen_Iio hg (fun _ hy => Iio_subset_Iio (le_of_lt hy)) hp
        (fun j => restrict_bound hbound (Iic_subset_Iio.mpr (hp j).1))

end M205Aux

open M205Aux

theorem verifiedM205 : M205 := by
  intro a g
  constructor
  · exact fun hg h => whole a (fun k x _ => hg k x) h
  · exact fun _ hg hc h => half a hg hc h

end Sphere.Proofs
