import SphereWork.M581.PathCalculus
import SphereWork.M581.ContactArc

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks Filter Module
open scoped Topology BigOperators RealInnerProductSpace

noncomputable section

def tangentialAcc (X u a : Points 8) : Points 8 :=
  fun i => a i + ‖u i‖^2 • X i

theorem gram_split (X u a : Points 8) (i j : Fin 8) :
    gramSecond X u a i j = edgeB X u i j + edgeD X (tangentialAcc X u a) i j := by
  simp only [gramSecond,edgeB,edgeD,tangentialAcc,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem quad_along {X y u a : Points 8} {q : ℝ} {f : ℝ → ℝ} (hx : UnitPoints X)
    (hb : balanced f X q y) (hd : ∀ i, gramSecond X u a i i = 0)
    (he : ∀ i j, ⟪X i,X j⟫ = q → gramSecond X u a i j = 0) :
    sumEdges (secondAlong f X u a) = quad f X q y u := by
  let z := tangentialAcc X u a
  have hz : Tangent X z := by
    apply tangent_by_diagonal
    intro i
    have h := hd i
    rw [gram_split,edgeB_self hx,zero_add] at h
    exact h
  have hid (i j : Fin 8) : secondAlong f X u a i j =
      quadTerm f X q y u i j + lagCoeff f X q y i j * edgeD X z i j := by
    have hw : weight X q y i j * gramSecond X u a i j = 0 := by
      by_cases h : ⟪X i,X j⟫ = q
      · rw [he i j h,mul_zero]
      · simp [weight,h]
    unfold secondAlong quadTerm lagCoeff z
    rw [gram_split] at hw ⊢
    linear_combination -hw
  rw [← add_zero (quad _ _ _ _ _),← hb z hz]
  simp only [sumEdges,hid,quad,Finset.sum_add_distrib]

theorem positive_direction {X y : Points 8} {q : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hb : balanced f X q y) (harc : goodArc X q f) :
    UnitPoints X ∧ Centered X ∧ ∃ u ∈ contactKernel X q, 0 < quad f X q y u := by
  obtain ⟨γ,rfl,hc,hnear,hpos⟩ := harc
  have h0 := hnear.self_of_nhds
  have hd (i : Fin 8) : edgeD (γ 0) (pathVel γ 0) i i = 0 ∧
      gramSecond (γ 0) (pathVel γ 0) (pathAcc γ) i i = 0 := by
    apply gram_constant (c:=1) hc
    filter_upwards [hnear] with t ht
    rw [real_inner_self_eq_norm_sq,ht.1 i,one_pow]
  have he (i j : Fin 8) (hij : ⟪γ 0 i,γ 0 j⟫ = q) :
      edgeD (γ 0) (pathVel γ 0) i j = 0 ∧
      gramSecond (γ 0) (pathVel γ 0) (pathAcc γ) i j = 0 :=
    gram_constant (c:=q) hc (hnear.mono fun _ ht => ht.2.2 i j hij)
  refine ⟨h0.1,h0.2.1,pathVel γ 0,mem_contactKernel.mpr ⟨?_,?_,?_⟩,?_⟩
  · exact tangent_by_diagonal fun i => (hd i).1
  · exact centered_deriv hc (hnear.mono fun _ ht => ht.2.1)
  · intro e h
    exact (he e.1 e.2 h.2).1
  · rw [energy_twice_along hc hf] at hpos
    exact hpos.trans_eq (quad_along h0.1 hb (fun i => (hd i).2) (fun i j h => (he i j h).2))

theorem positive_at {ε q : ℝ} {X : Points 8} (hε : 0 < ε) (he : ε < 1/75)
    (hs : 0 < atomScale ε) (hm : 256*atomScale ε < ε*Real.sqrt ε)
    (hq : q = 1/3-ε) (hX : AsZ X q) (hn : (activeAt X q).ncard = 12)
    (hrank : centeredContactRank X q = 9) (harc : goodArc X q (leftAtom ε)) :
    centeredPositive X q (leftAtom ε) := by
  obtain ⟨y,ht,hc,hb⟩ := equilibrium hε he hs hm hq hX
  have hf : ContDiff ℝ 2 (leftAtom ε) := by unfold leftAtom; fun_prop
  obtain ⟨hx,hcx,u,hu,hp⟩ := positive_direction hf hb harc
  refine positive_of_quad ht hc hb ?_
  intro v hv hv'
  exact quad_positive hx hcx (by linarith) (by linarith) hn hrank hb hu hp hv hv'

end
end Sphere.Proofs.M581Work
