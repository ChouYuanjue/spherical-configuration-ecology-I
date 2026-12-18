/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Agreement.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Implicit

/-!
# Identification with any reduced germ

For fixed nonzero h the change of variables on the stable space is invertible.
The local minimum in the definition of a reduced germ therefore solves the
scaled stable equation. Its solution is locally unique in the IFT chart.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def value (hm : M610) (x : Key) := scaled (x,branch hm x)

theorem value_smooth (hm : M610) : ContDiffAt ℝ ∞ (value hm) 0 := by
  have ht : ContDiffAt ℝ ∞ (fun x => (x,branch hm x)) 0 := contDiffAt_id.prodMk (branch_smooth hm)
  have hs : ContDiffAt ℝ ∞ scaled (0,branch hm 0) := by rw [branch_zero]; exact scaled_smooth
  exact hs.comp 0 ht

theorem force_deriv {x : Key} {v : S} (hd : DifferentiableAt ℝ scaled (x,v)) :
    HasFDerivAt (fun w => scaled (x,w)) (force (x,v)) v := by
  have hp : HasFDerivAt (fun w => (x,w)) (ContinuousLinearMap.inr ℝ Key S) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  exact hd.hasFDerivAt.comp v hp

private def good (hm : M610) (y : Domain) : Prop :=
  DifferentiableAt ℝ scaled y ∧ (force y = 0 ↔ branch hm y.1 = y.2) ∧
  ∀ h c, h ≠ 0 → y.1.1 = param h c →
    Energy (dot (tunedPent (h^2)⁻¹ c 0)) (pentChart (h • y.1.2) (h^2 • (y.2 : V))) =
      bias h c + h^4 * scaled y

private theorem good_near (hm : M610) : ∀ᶠ y in 𝓝 (0 : Domain), good hm y := by
  have hproj : Tendsto project (𝓝 0) (𝓝 0) :=
    (show Continuous project by unfold project; fun_prop).tendsto 0
  filter_upwards [scaled_diff,branch_unique hm,hproj.eventually (scaled_exact hm)]
    with y hd hu he
  refine ⟨hd,hu,?_⟩
  obtain ⟨⟨p,z⟩,v⟩ := y
  intro h c hh hp
  change p = param h c at hp
  subst p
  exact he hh c

def chartReady (hm : M610) (p : Param) : Prop :=
  ∀ᶠ u in 𝓝 (0 : Plane × S), ∀ᶠ y in 𝓝 ((p,u.1),u.2), good hm y

theorem ready_near (hm : M610) : ∀ᶠ p in 𝓝 (0 : Param), chartReady hm p := by
  let f : Param × Plane × S → Domain := fun x => ((x.1,x.2.1),x.2.2)
  have ht : Tendsto f (𝓝 (0,0)) (𝓝 0) := (show Continuous f by unfold f; fun_prop).tendsto _
  exact (ht.eventually (good_near hm).eventually_nhds).curry_nhds

open scoped Classical in
private def intoStable (v : V) : S :=
  if hv : inStableBlock v then ⟨v,hv⟩ else 0

private theorem intoStable_eq {v : V} (hv : inStableBlock v) : (intoStable v : V) = v := by
  simp [intoStable,hv]

private theorem intoStable_lim : Tendsto intoStable (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun x : V => ‖x‖) ?_ ?_
  · intro x
    unfold intoStable
    split
    · exact le_rfl
    · simp
  · simpa using (continuous_norm.tendsto (0 : V))

set_option maxHeartbeats 600000 in
theorem agreement (hm : M610) {h c : ℝ} (hh : h ≠ 0) (hr : chartReady hm (param h c))
    {W : Plane → V} {P : Plane → ℝ} (hw : reducedPent (tunedPent (h^2)⁻¹ c 0) W P) :
    ∀ᶠ z in 𝓝 (0 : Plane),
      h^2 • (branch hm (param h c,z) : V) = W (h • z) ∧
      P (pentInvariant (h • z)) = bias h c + h^4 * value hm (param h c,z) := by
  obtain ⟨hw0,hw,_,δ,hδ,hmin⟩ := hw
  let p := param h c
  let v (z : Plane) : S := (h^2)⁻¹ • intoStable (W (h • z))
  have ht : Tendsto (fun z : Plane => h • z) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : Plane => h • z) by fun_prop).tendsto 0
  have hwlim : Tendsto (fun z : Plane => W (h • z)) (𝓝 0) (𝓝 0) := by
    have h₁ := hw.continuousAt.tendsto.comp ht
    rw [hw0] at h₁
    exact h₁
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    have h₁ := (tendsto_const_nhds (x := (h^2)⁻¹)).smul (intoStable_lim.comp hwlim)
    rw [smul_zero] at h₁
    exact h₁
  have hpair : Tendsto (fun z => (z,v z)) (𝓝 0) (𝓝 (0 : Plane × S)) :=
    tendsto_id.prodMk_nhds hv
  have hs : ∀ᶠ z in 𝓝 (0 : Plane), ‖h • z‖ < δ := by
    have h₁ := ht.norm
    rw [norm_zero] at h₁
    exact h₁.eventually (gt_mem_nhds hδ)
  filter_upwards [hs,hpair.eventually hr] with z hz hgood
  obtain ⟨hstable,hsmall,he,hstrict⟩ := hmin (h • z) hz
  have ha : h^2 • (v z : V) = W (h • z) := by
    change h^2 • (h^2)⁻¹ • (intoStable (W (h • z)) : V) = _
    rw [smul_inv_smul₀ (pow_ne_zero 2 hh),intoStable_eq hstable]
  have hg : good hm ((p,z),v z) := hgood.self_of_nhds
  have hval : P (pentInvariant (h • z)) = bias h c + h^4*scaled ((p,z),v z) := by
    rw [he,← ha]
    exact hg.2.2 h c hh rfl
  have hloc : IsLocalMin (fun w => scaled ((p,z),w)) (v z) := by
    have ht₁ : Tendsto (fun w : S => ((p,z),w)) (𝓝 (v z)) (𝓝 ((p,z),v z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have ht₂ : Continuous fun w : S => ‖h^2 • (w : V)‖ :=
      ((show Continuous (fun _ : S => h^2) from continuous_const).smul toV_smooth.continuous).norm
    have hb : ‖h^2 • (v z : V)‖ < δ := by rw [ha]; exact hsmall
    filter_upwards [ht₁.eventually hgood,(ht₂.tendsto (v z)).eventually (gt_mem_nhds hb)]
      with w hwgood hwsmall
    have hle : P (pentInvariant (h • z)) ≤ Energy (dot (tunedPent (h^2)⁻¹ c 0))
        (pentChart (h • z) (h^2 • (w : V))) := by
      by_cases hwe : h^2 • (w : V) = W (h • z)
      · rw [hwe,he]
      · exact (hstrict _ (stable.smul_mem _ w.property) hwsmall hwe).le
    have hh₁ : good hm ((p,z),w) := hwgood
    have hweq : Energy (dot (tunedPent (h^2)⁻¹ c 0))
        (pentChart (h • z) (h^2 • (w : V))) = bias h c + h^4*scaled ((p,z),w) :=
      hh₁.2.2 h c hh rfl
    rw [hval,hweq] at hle
    exact le_of_mul_le_mul_left (le_of_add_le_add_left hle) (by positivity : 0 < h^4)
  have hb := hg.2.1.mp (hloc.hasFDerivAt_eq_zero (force_deriv hg.1))
  change branch hm (p,z) = v z at hb
  unfold value
  rw [show param h c = p from rfl,hb]
  exact ⟨ha,hval⟩

end
end Sphere.Proofs.M623
