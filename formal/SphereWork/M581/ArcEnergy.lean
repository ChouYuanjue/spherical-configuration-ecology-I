import SphereWork.M581.Stationarity

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks Filter Module
open scoped Topology BigOperators RealInnerProductSpace

noncomputable section

def carry (Q : O) (σ : Equiv.Perm (Fin 8)) (X : Points 8) : Points 8 :=
  fun i => Q (X (σ i))

theorem carry_inner (Q : O) (σ : Equiv.Perm (Fin 8)) (X : Points 8) (i j : Fin 8) :
    ⟪carry Q σ X i,carry Q σ X j⟫ = ⟪X (σ i),X (σ j)⟫ := Q.inner_map_map _ _

theorem carry_unit (Q : O) (σ : Equiv.Perm (Fin 8)) {X : Points 8} (hx : UnitPoints X) :
    UnitPoints (carry Q σ X) := by
  intro i
  exact (Q.norm_map _).trans (hx _)

theorem carry_center (Q : O) (σ : Equiv.Perm (Fin 8)) {X : Points 8} (hx : Centered X) :
    Centered (carry Q σ X) :=
  transfer_center Q.symm σ (fun _ => Q.symm_apply_apply _) hx

theorem carry_smooth (Q : O) (σ : Equiv.Perm (Fin 8)) {γ : ℝ → Points 8}
    (h : ContDiffAt ℝ 2 γ 0) : ContDiffAt ℝ 2 (fun t => carry Q σ (γ t)) 0 := by
  apply contDiffAt_pi.mpr
  intro i
  exact Q.contDiff.contDiffAt.comp 0 (contDiffAt_pi.mp h (σ i))

theorem carry_between {q : ℝ} (hl : (8:ℝ)/25 < q) (hu : q < 1/3)
    {X Y : Points 8} (hx : AsZ X q) (hy : AsZ Y q) :
    ∃ (Q : O) (σ : Equiv.Perm (Fin 8)), carry Q σ Y = X := by
  obtain ⟨x,y,h,U,α,hU⟩ := align_AsZ hl hu hx
  obtain ⟨u,v,k,V,β,hV⟩ := align_AsZ hl hu hy
  obtain ⟨rfl,rfl⟩ := h.eq_roots k
  refine ⟨V.trans U.symm,α.trans β.symm,?_⟩
  funext i
  change U.symm (V (Y (β.symm (α i)))) = X i
  rw [hV,β.apply_symm_apply,← hU,U.symm_apply_apply]

theorem energy_twice (f : ℝ → ℝ) (X : Points 8) :
    2 * Energy (dot f) X =
      ∑ i, ∑ j, if i = j then 0 else f ⟪X i,X j⟫ := by
  exact twice_sumEdges (fun i j => f ⟪X i,X j⟫) (fun i j => by rw [real_inner_comm])

theorem energy_carry (f : ℝ → ℝ) (Q : O) (σ : Equiv.Perm (Fin 8)) (X : Points 8) :
    Energy (dot f) (carry Q σ X) = Energy (dot f) X := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [energy_twice,energy_twice,← Equiv.sum_comp σ
    (fun i => ∑ j, if i = j then 0 else f ⟪X i,X j⟫)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else f ⟪X (σ i),X j⟫)]
  simp only [carry_inner,Equiv.apply_eq_iff_eq]

theorem centered_energy_id {X : Points 8} (hx : UnitPoints X) (hc : Centered X) :
    Energy (dot id) X = -4 := by
  have hr (i : Fin 8) : (∑ j, if i = j then 0 else id ⟪X i,X j⟫) = -1 := by
    have he (j : Fin 8) : (if i = j then 0 else id ⟪X i,X j⟫) =
        ⟪X i,X j⟫ - (if i = j then 1 else 0) := by
      by_cases h : i = j
      · subst j
        simp [hx i]
      · simp [h]
    simp_rw [he]
    rw [Finset.sum_sub_distrib,← inner_sum,show ∑ j, X j = 0 from hc,inner_zero_right]
    simp
  have h := energy_twice id X
  simp_rw [hr] at h
  norm_num at h
  linarith

def atomOffset (s : ℝ) := sumEdges (n:=8) (fun _ _ => 2/s^2) + (2/s^2)*s*(-4)

theorem energy_threshold {ε : ℝ} (hs : 0 < atomScale ε) {X : Points 8}
    (hx : UnitPoints X) (hc : Centered X) :
    Energy (dot (thresholdPot (atomScale ε))) X =
      Energy (dot (leftAtom ε)) X - atomOffset (atomScale ε) := by
  let s := atomScale ε
  have he (t : ℝ) : thresholdPot s t = leftAtom ε t - (2/s^2 + (2/s^2)*s*t) := by
    rw [thresholdPot,ite_eq_right hs.ne']
    change _ = 2/s^2 * Real.exp (s*t) - _
    ring
  change Energy (dot (thresholdPot s)) X = Energy (dot (leftAtom ε)) X -
    (sumEdges (n:=8) (fun _ _ => 2/s^2) + (2/s^2)*s*(-4))
  rw [← centered_energy_id hx hc]
  simp only [Energy,dot,he,id_eq,sumEdges,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.mul_sum]

theorem same_second {f g : ℝ → ℝ} {c : ℝ} (h : f =ᶠ[𝓝 (0:ℝ)] fun t => g t - c) :
    iteratedDeriv 2 f 0 = iteratedDeriv 2 g 0 := by
  have he : deriv f =ᶠ[𝓝 (0:ℝ)] deriv g := by
    filter_upwards [h.deriv] with t ht
    exact ht.trans (deriv_sub_const c)
  simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  exact he.deriv.eq_of_nhds

end
end Sphere.Proofs.M581Work
