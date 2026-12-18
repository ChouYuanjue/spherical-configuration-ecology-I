import SphereTasks.Part3
import SphereTasks.Part5
import SphereWork.M578.Curve

namespace Sphere.Proofs
open Sphere.Tasks M578Work Filter
open scoped Topology

theorem verifiedM578 (hM351 : M351) (hM356 : M356) (hM569 : M569) (hM576 : M576) (hM577 : M577) : M578 := by
  -- M577 gives positive curvature even when s ε = 0. This makes the
  -- separate zero-block minimization in M356 unnecessary.
  clear hM356
  intro s hs
  obtain ⟨r,hr,hg⟩ := hM577 s hs
  obtain ⟨η,hη,angles⟩ := angle_neighborhood hr
  have gap : 0 < 1/3 - jointQ := by
    unfold jointQ
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]
  filter_upwards [hM569 s hs 1 zero_lt_one,hM576 s hs η hη,hg,self_mem_nhdsWithin,
    (eventually_lt_nhds gap).filter_mono nhdsWithin_le_nhds] with ε existence contacts curve he hε
  change 0 < ε at he
  let q := 1/3 - ε
  obtain ⟨γ,cγ,zγ,gγ⟩ := curve
  have hc : ∀ θ ∈ Set.Ioo (-r) r, OnContactCurve γ (s ε) q θ := gγ
  have forward (X : Points 8) (m : centerCapMin (s ε) q X) : AsZ X q := by
    obtain ⟨Y,xy,_,cy,near⟩ := contacts X m
    have uy := unit_of_shape xy m.1.1.2
    obtain ⟨θ,ht,ρ,hρ,d⟩ := angles he uy cy.1 near
    obtain ⟨v,c,⟨τ,hτ,d'⟩,_⟩ := hc θ ht
    have eq := xy.trans (shape_same_ray uy v.1.2 cy c hρ hτ d d')
    exact asZ_of_shape (minimum_at_zero cγ hc m ht eq) zγ
  obtain ⟨W,mw⟩ := existence.1
  refine ⟨⟨W,mw⟩,fun X => ⟨forward X,?_⟩,fun X Y mx my =>
    same_shape (forward X mx) (forward Y my) mx.1.1⟩
  intro z
  have lower : jointQ ≤ q := by unfold q; linarith
  have upper : q ≤ 1/3 := by unfold q; linarith
  obtain ⟨⟨cfg,center,cap,_⟩,_⟩ := (hM351.1 q lower upper).2 X z
  have eq := same_shape z (forward W mw) cfg
  exact ⟨⟨cfg,center,cap⟩,fun Y hY =>
    (energy_shape (thresholdPot (s ε)) eq).trans_le (mw.2 Y hY)⟩

end Sphere.Proofs
