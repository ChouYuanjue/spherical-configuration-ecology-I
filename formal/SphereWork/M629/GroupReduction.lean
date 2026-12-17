import SphereWork.M629.Plane
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

noncomputable section
namespace Sphere.Proofs.M629Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma iso_eq_one_of_labels {n : ℕ} {X : Points n} (hs : FullRank X) (f : O)
    (hf : ∀ i, f (X i) = X i) : f = 1 := by
  let D : E →ₗ[ℝ] E := f.toLinearEquiv.toLinearMap - LinearMap.id
  have hker : Submodule.span ℝ (Set.range X) ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (X i) - X i = 0
    simp [hf i]
  rw [show Submodule.span ℝ (Set.range X) = ⊤ from hs] at hker
  apply LinearIsometryEquiv.ext
  intro x
  have h : x ∈ LinearMap.ker D := hker (Submodule.mem_top : x ∈ ⊤)
  change f x - x = 0 at h
  exact sub_eq_zero.mp h

lemma labels_of_preserves {n : ℕ} {X : Points n} (hx : Configuration X) (f : O)
    (hf : Preserves X f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (X i) = X (σ i) := by
  classical
  have hr (i : Fin n) : ∃ j, f (X i) = X j := by
    have hm : f (X i) ∈ f '' Set.range X := ⟨X i, Set.mem_range_self i,rfl⟩
    rw [hf] at hm
    obtain ⟨j,hj⟩ := hm
    exact ⟨j,hj.symm⟩
  choose σ hσ using hr
  have hinj : Function.Injective σ := by
    intro i j h
    apply hx.1
    apply f.injective
    rw [hσ i,hσ j,h]
  exact ⟨Equiv.ofBijective σ ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩,hσ⟩

lemma preserves_of_labels {n : ℕ} (X : Points n) (f : E → E) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, f (X i) = X (σ i)) : Preserves X f := by
  ext y
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨σ i,(hσ i).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := σ.surjective j
    exact ⟨X i,Set.mem_range_self i,(hσ i).trans (congrArg X hi)⟩

lemma powers_labels {n : ℕ} (X : Points n) (f : O) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, f (X i) = X (σ i)) (m : ℕ) (i : Fin n) :
    (f ^ m) (X i) = X ((σ ^ m) i) := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [pow_succ' f,pow_succ' σ]
    change f ((f^m) (X i)) = X (σ ((σ^m) i))
    rw [hm,hσ]

lemma prime_perm_period {n p : ℕ} (σ : Equiv.Perm (Fin n)) (hp : p.Prime)
    (hpow : σ^p = 1) (i : Fin n) (hi : σ i ≠ i) :
    Function.minimalPeriod (σ : Fin n → Fin n) i = p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hper : Function.IsPeriodicPt (σ : Fin n → Fin n) p i := by
    change (σ : Fin n → Fin n)^[p] i = i
    rw [← Equiv.Perm.coe_pow,hpow]
    rfl
  exact Function.minimalPeriod_eq_prime hper hi

lemma orbit_injective {n p : ℕ} (σ : Equiv.Perm (Fin n)) (hp : p.Prime)
    (hpow : σ^p = 1) (i : Fin n) (hi : σ i ≠ i) :
    Function.Injective (fun j : Fin p => (σ ^ j.val) i) := by
  intro a b h
  apply Fin.ext
  have hm := prime_perm_period σ hp hpow i hi
  have ha : a.val ∈ Set.Iio (Function.minimalPeriod (σ : Fin n → Fin n) i) := by
    rw [hm]
    exact a.isLt
  have hb : b.val ∈ Set.Iio (Function.minimalPeriod (σ : Fin n → Fin n) i) := by
    rw [hm]
    exact b.isLt
  apply Function.iterate_injOn_Iio_minimalPeriod ha hb
  simpa only [Equiv.Perm.coe_pow] using h

lemma nontrivial_ortho {n : ℕ} (X : Points n) (hn : ¬Trivial X) :
    ∃ f : O, f ≠ 1 ∧ Preserves X f := by
  by_contra! hc
  apply hn
  ext g
  constructor
  · rintro ⟨⟨f, rfl⟩, hf⟩
    have he : f = 1 := by by_contra hne; exact hc f hne hf
    subst f
    exact Set.mem_singleton_iff.mpr rfl
  · intro hg
    have he : g = id := Set.mem_singleton_iff.mp hg
    subst g
    exact ⟨⟨1,rfl⟩,by simp [Preserves]⟩

/-- A nonidentity symmetry yields a prime-order faithful label action. -/
lemma prime_symmetry (X : Points 7) (hx : Configuration X) (hspan : FullRank X)
    (hnt : ¬Trivial X) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 7 ∧
      ∃ f : O, ∃ σ : Equiv.Perm (Fin 7), f ≠ 1 ∧ f^p = 1 ∧ σ^p = 1 ∧
        (∀ i, f (X i) = X (σ i)) := by
  obtain ⟨F,hF,hFX⟩ := nontrivial_ortho X hnt
  obtain ⟨ρ,hρ⟩ := labels_of_preserves hx F hFX
  have he : ρ ≠ 1 := by
    intro h
    apply hF
    apply iso_eq_one_of_labels hspan F
    intro i
    rw [hρ,h]
    rfl
  have hs : orderOf ρ ≠ 1 := fun h => he (orderOf_eq_one_iff.mp h)
  have hpos : 0 < orderOf ρ := orderOf_pos ρ
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hs
  let r := orderOf ρ / p
  let f := F^r
  let σ := ρ^r
  have hσOrd : orderOf σ = p := orderOf_pow_orderOf_div hpos.ne' hd
  have hσpow : σ^p = 1 := by rw [← hσOrd,pow_orderOf_eq_one]
  have hl (i : Fin 7) : f (X i) = X (σ i) := powers_labels X F ρ hρ r i
  have hi : ∃ i, σ i ≠ i := by
    by_contra! h
    have heq : σ = 1 := Equiv.ext (fun i => by change σ i = i; exact h i)
    rw [heq,orderOf_one] at hσOrd
    exact hp.ne_one hσOrd.symm
  obtain ⟨i,hi⟩ := hi
  have hp7 : p ≤ 7 := by
    rw [← prime_perm_period σ hp hσpow i hi]
    simpa using (Function.minimalPeriod_le_card (f := (σ : Fin 7 → Fin 7)) (x := i))
  have hfne : f ≠ 1 := by
    intro hF1
    apply hi
    apply hx.1
    rw [← hl i,hF1]
    rfl
  have hfpow : f^p = 1 := by
    apply iso_eq_one_of_labels hspan
    intro k
    rw [powers_labels X f σ hl p k,hσpow]
    rfl
  exact ⟨p,hp,hp7,f,σ,hfne,hfpow,hσpow,hl⟩

end Sphere.Proofs.M629Work
