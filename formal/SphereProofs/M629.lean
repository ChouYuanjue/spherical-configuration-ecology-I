import SphereTasks.Part3
import SphereTasks.Part4
import SphereTasks.Part6
import SphereTasks.Part7
import SphereWork.M629.RingCompare

/-! Proof of the nontrivial-symmetry reduction for the seven-point budget.
Prime orders at least five are excluded by the cap. Order two is handled by a
compact minimum in the fixed-label class using M716, and order three uses M444
on the two latitude rings. Reused helpers are attributed in the work modules. -/
noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks M629Work
open scoped RealInnerProductSpace

theorem verifiedM629 (hM628 : M628) (hM716 : M716) (hM444 : M444)
    (hM320 : M320) (hM401 : M401) : M629 := by
  intro X hx hn hb
  have hcap := (hM628.2 X hx.2 hb).2
  have hspan := full_span_seven hx.2 hcap
  obtain ⟨p,hp,_,f,σ,hf,hfp,hσp,hσ⟩ := prime_symmetry X hx hspan hn
  have hlo : 2 ≤ p := hp.two_le
  have hp4 : p ≤ 4 := by
    by_contra! h
    exact no_large_prime X hx hcap hspan p hp (by omega) f σ hf hfp hσp hσ
  have hc : p = 2 ∨ p = 3 := by
    have hh : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬Nat.Prime 4) hp
    omega
  rcases hc with rfl | rfl
  · have hpres := preserves_of_labels X f σ hσ
    rcases involution_classification f hf hfp with hinv | hhalf | hmirror
    · exact (no_central_inversion X hx f hpres hinv).elim
    · obtain ⟨u,hu,he⟩ := hhalf
      have hpr : Preserves X (halfTurn u) := by rwa [← show (fun x : E => f x)=halfTurn u from funext he]
      exact ⟨X,hx,hcap,Or.inl ⟨u,hu,hpr⟩,le_rfl⟩
    · obtain ⟨u,hu,he⟩ := hmirror
      have hm : Mirror X u :=
        ⟨hu,by rwa [← show (fun x : E => f x)=reflection u from funext he]⟩
      rcases mirror_fixed_one_or_three hx hm hcap with h1|h3
      · obtain ⟨Y,hY,hYcap,hYm,⟨v,hv⟩,hYen⟩ :=
          paired_reference_competitor hM628 hM716 hM320 hM401 hx hm h1 hb
        exact ⟨Y,hY,hYcap,Or.inl (half_of_perpendicular hY hYm hv),hYen⟩
      · exact ⟨X,hx,hcap,Or.inr ⟨u,hm,h3⟩,le_rfl⟩
  · obtain ⟨Y,hY,hYcap,hthree,hYen⟩ :=
      order_three_competitor hM628 hM444 hx hcap hb f σ hf hfp hσ
    exact ⟨Y,hY,hYcap,Or.inr hthree,hYen⟩

end Sphere.Proofs
