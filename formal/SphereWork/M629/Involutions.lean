import SphereWork.M629.Canonical
import SphereWork.M629.Mirrors
import Mathlib.Tactic.Group

noncomputable section
namespace Sphere.Proofs.M629Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma conj_apply (Q f : O) (x : E) : (Q * f * Q⁻¹) (Q x) = Q (f x) := by
  simp [LinearIsometryEquiv.coe_mul,LinearIsometryEquiv.coe_inv,Function.comp_apply]

lemma conjugate_power (Q f : O) (n : ℕ) : (Q*f*Q⁻¹)^n = Q*f^n*Q⁻¹ := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ,pow_succ,hn]
    calc
      (Q*f^n*Q⁻¹)*(Q*f*Q⁻¹) = Q*f^n*(Q⁻¹*Q)*f*Q⁻¹ := by simp only [mul_assoc]
      _ = Q*(f^n*f)*Q⁻¹ := by simp only [inv_mul_cancel,mul_one,mul_assoc]

lemma iso_map_reflection (Q : O) (u x : E) :
    Q (reflection u x) = reflection (Q u) (Q x) := by
  have ht : ⟪Q x,Q u⟫ = ⟪x,u⟫ :=
    LinearIsometry.inner_map_map Q.toLinearIsometry x u
  simp [reflection,ht,map_sub,map_smul]

lemma iso_map_halfTurn (Q : O) (u x : E) :
    Q (halfTurn u x) = halfTurn (Q u) (Q x) := by
  have ht : ⟪Q x,Q u⟫ = ⟪x,u⟫ :=
    LinearIsometry.inner_map_map Q.toLinearIsometry x u
  simp [halfTurn,ht,map_sub,map_smul]

private lemma rotC_reflect (x : E) : rotC 1 (-1) x = reflection north x := by
  unfold reflection
  rw [inner_north]
  ext i
  fin_cases i <;> simp [rotC,horizontal,xyz,north] <;> ring

private lemma rotC_half (x : E) : rotC (-1) 1 x = halfTurn north x := by
  unfold halfTurn
  rw [inner_north]
  ext i
  fin_cases i <;> simp [rotC,horizontal,xyz,north] <;> ring

private lemma rotC_negate (x : E) : rotC (-1) (-1) x = -x := by
  ext i
  fin_cases i <;> simp [rotC,horizontal,xyz]

lemma involution_classification (f : O) (hneq : f ≠ 1) (h2 : f^2 = 1) :
    (∀ x, f x = -x) ∨
    (∃ u : E, ‖u‖ = 1 ∧ ∀ x, f x = halfTurn u x) ∨
    (∃ u : E, ‖u‖ = 1 ∧ ∀ x, f x = reflection u x) := by
  obtain ⟨Q,z,s,hz,hs,hF⟩ := axis_classification f
  have hpow : (Q*f*Q⁻¹)^2 = 1 := by rw [conjugate_power,h2]; simp
  have hz2 := (rotC_parameters_of_power_eq_one (Q*f*Q⁻¹) z s hF 2 hpow).1
  have hzs : z=1 ∨ z=-1 := by
    have he : (z-1)*(z+1)=0 := by calc
      _ = z^2-1 := by ring
      _ = _ := by rw [hz2,sub_self]
    rcases mul_eq_zero.mp he with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  let u := Q.symm north
  have hu : ‖u‖=1 := by simp [u,norm_north]
  have hQu : Q u = north := Q.apply_symm_apply _
  have hmap (x : E) : Q (f x) = rotC z s (Q x) := (conj_apply Q f x).symm.trans (hF (Q x))
  rcases hzs with hz1 | hzm
  · rw [hz1] at hmap
    rcases hs with hs1 | hsm
    · exfalso
      apply hneq
      apply LinearIsometryEquiv.ext
      intro x
      apply Q.injective
      change Q (f x) = Q x
      simpa only [hs1,rotC_one] using hmap x
    · refine Or.inr (Or.inr ⟨u,hu,?_⟩)
      intro x
      apply Q.injective
      rw [iso_map_reflection,hQu]
      simpa only [hsm,rotC_reflect] using hmap x
  · rw [hzm] at hmap
    rcases hs with hs1 | hsm
    · refine Or.inr (Or.inl ⟨u,hu,?_⟩)
      intro x
      apply Q.injective
      rw [iso_map_halfTurn,hQu]
      simpa only [hs1,rotC_half] using hmap x
    · refine Or.inl (fun x => Q.injective ?_)
      rw [map_neg]
      simpa only [hsm,rotC_negate] using hmap x


private lemma reflection_self (u : E) (hu : ‖u‖=1) : reflection u u = -u := by
  rw [reflection,real_inner_self_eq_norm_sq,hu,one_pow]
  module

private lemma reflection_comm (u v x : E) (h : ⟪u,v⟫=0) :
    reflection u (reflection v x) = reflection v (reflection u x) := by
  have h' : ⟪v,u⟫=0 := by rwa [real_inner_comm u v]
  simp [reflection,inner_sub_left,real_inner_smul_left,h,h']
  module

private lemma in_reflection_line (w x : E) (h : reflection w x = -x) :
    x = ⟪x,w⟫ • w := by
  have he : (2:ℝ) • x = (2*⟪x,w⟫) • w := by
    calc
      _ = x-(-x) := by module
      _ = x-(reflection w x) := by rw [h]
      _ = _ := by unfold reflection; abel
  have he' := congrArg (fun y : E => (1/2:ℝ) • y) he
  simpa only [smul_smul,show (1/2:ℝ)*2=1 by norm_num, one_smul, ←mul_assoc,one_mul] using he'

lemma half_of_perpendicular {X : Points 7} {u v : E} (hx : Configuration X)
    (hu : Mirror X u) (hv : Perpendicular X u v) : sevenHalf X := by
  let a := mirror_as_iso u hu.1
  let b := mirror_as_iso v hv.1.1
  let f : O := a*b
  have hfx (x : E) : f x = reflection u (reflection v x) := by rfl
  have hfp : Preserves X f := by
    change (fun x : E => reflection u (reflection v x)) '' Set.range X = Set.range X
    calc
      _ = reflection u '' (reflection v '' Set.range X) :=
        (Set.image_image (reflection u) (reflection v) (Set.range X)).symm
      _ = _ := by rw [hv.1.2,hu.2]
  have hfu : f u = -u := by
    rw [hfx]
    have hvu : ⟪u,v⟫=0 := hv.2
    have hvf : reflection v u = u := by simp [reflection,hvu]
    rw [hvf,reflection_self u hu.1]
  have hfv : f v = -v := by
    rw [hfx,reflection_self v hv.1.1]
    have horth : ⟪v,u⟫=0 := (real_inner_comm u v).trans hv.2
    simp [reflection,inner_neg_left,horth]
  have hfne : f ≠ 1 := by
    intro hf
    rw [hf] at hfu
    change u = -u at hfu
    have hz : u=0 := by
      have h2 : (2:ℝ) • u=0 := by rw [two_smul]; nth_rw 1 [hfu]; exact neg_add_cancel u
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    simpa [hz] using hu.1
  have h2 : f^2=1 := by
    apply LinearIsometryEquiv.ext
    intro x
    rw [pow_two]
    change f (f x)=x
    rw [hfx,hfx,reflection_comm u v (reflection u (reflection v x)) hv.2]
    rw [mirrorPartner_involutive hu.1 (reflection v x),mirrorPartner_involutive hv.1.1 x]
  rcases involution_classification f hfne h2 with hneg | hh | hr
  · exact False.elim (no_central_inversion X hx f hfp hneg)
  · obtain ⟨w,hw,he⟩ := hh
    exact ⟨w,hw,by rwa [← show (fun x : E => f x)=halfTurn w from funext he]⟩
  · obtain ⟨w,hw,he⟩ := hr
    have huu := in_reflection_line w u ((he u).symm.trans hfu)
    have hvv := in_reflection_line w v ((he v).symm.trans hfv)
    have hnu : ⟪u,w⟫ ≠ 0 := by
      intro h
      have hz : u=0 := by rw [h,zero_smul] at huu; exact huu
      simpa [hz] using hu.1
    have hnv : ⟪v,w⟫ ≠ 0 := by
      intro h
      have hz : v=0 := by rw [h,zero_smul] at hvv; exact hvv
      simpa [hz] using hv.1.1
    have hw' : ⟪w,w⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hw,one_pow]
    have heq : ⟪u,v⟫ = ⟪u,w⟫ * ⟪v,w⟫ := by
      calc
        _ = ⟪⟪u,w⟫ • w, ⟪v,w⟫ • w⟫ := congrArg₂ (inner ℝ) huu hvv
        _ = _ := by rw [real_inner_smul_left,real_inner_smul_right,hw',mul_one]
    rw [hv.2] at heq
    exact False.elim ((mul_ne_zero hnu hnv) heq.symm)

end Sphere.Proofs.M629Work
