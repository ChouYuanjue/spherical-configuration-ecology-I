import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import SphereWork.M504.Finite
import SphereWork.M504.KernelAgreement
import SphereWork.M504.GroupedWeights
import SphereWork.M504.Implicit
import SphereWork.M504.LocalMinBridge
import SphereWork.M504.RegularPath
import SphereWork.M504.Stabilizer

noncomputable section
open Metric Set Filter MeasureTheory
open scoped Topology BigOperators

namespace Sphere.Proofs
open Sphere.Tasks M504Work

private theorem small_along {W N : Type} [NormedAddCommGroup W] [NormedAddCommGroup N]
    {b : W → N} (hc : ContinuousAt b 0) (hb : b 0 = 0) :
    ∀ᶠ z in 𝓝 (0 : W), ‖b z‖ < 1 := by
  have h : ‖b 0‖ < 1 := by rw [hb,norm_zero]; exact zero_lt_one
  exact hc.norm.eventually (gt_mem_nhds h)

private theorem positive_along {W N : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    {g : W × N → N →L[ℝ] ℝ} (hg : ContDiff ℝ 2 g)
    {p : W → N} (hp : ContinuousAt p 0) (hp₀ : p 0 = 0)
    (h : ∀ v : N, v ≠ 0 → 0 < (fderiv ℝ g (0,0)) (0,v) v) :
    ∀ᶠ z in 𝓝 (0 : W), ∀ v : N, v ≠ 0 → 0 < (fderiv ℝ g (z,p z)) (0,v) v := by
  let H := fun t : W × N => (fderiv ℝ g t).comp (ContinuousLinearMap.inr ℝ W N)
  have hC : Continuous H := continuous_partial_fderiv hg
  have ht : Tendsto (fun z : W => H (z,p z)) (𝓝 0) (𝓝 (H (0,0))) := by
    have hc : ContinuousAt (fun z : W => H (z,p z)) 0 :=
      hC.continuousAt.comp (continuousAt_id.prodMk hp)
    change Tendsto _ _ (𝓝 (H (0,p 0))) at hc
    rwa [hp₀] at hc
  exact ht (positive_form_eventually (H:=H (0,0)) h)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem verifiedM504 (hM501 : M501) (hM502 : M502) (hM126 : M126) (hM204 : M204)
    (hM203 : M203) (hM128 : M128) : M504 := by
  classical
  intro n k m r f X hn hspec hreg hm hrank
  have hX : Configuration X := hreg.1.1.1
  have hR : FullRank X := hM128 n hn X (realizes_of_finite (finite_of_spectrum_minimum hspec hreg.1.1))
  obtain ⟨hk,w,a,c,hw,hf⟩ := hspec
  have hf' : ∀ t < 1, f t = c + finitePot a w t := hf
  have hBase := (closed_minimum hM203 hM204 hn hk hw hf' hreg.1).1
  let Q := normalSpace X
  let G : Vec m × Q → Q →L[ℝ] ℝ := normalGrad a w
  have hG : ContDiffAt ℝ 2 G ((0:Vec m),(0:Q)) := (normalGrad_smooth hX.2 a w).contDiffAt
  have hG0 : G (0,0) = 0 := by
    apply normalGrad_at_global hX.2 a w (0:Vec m)
    intro Y hY
    rw [normal_zero,objective_zero,objective_zero]
    exact hBase Y hY
  have hH₀ := hessian_positive_at_base (m:=m) hX hreg.2 hf'
  have hInv := positive_form_invertible hH₀
  obtain ⟨p,hp0,hp,hRoot,hUnique,hEq⟩ := implicit_branch hG hG0 hInv
  let D : Vec m →L[ℝ] Q := fderiv ℝ p 0
  let H₀ : Q →L[ℝ] (Q →L[ℝ] ℝ) := normalHess a w ((0:Vec m),0)
  let H : Q →ₗ[ℝ] Module.Dual ℝ Q := forgetStrongDual.toLinearMap.comp H₀.toLinearMap
  let K : Vec m →ₗ[ℝ] Module.Dual ℝ Q := weightsLinear X
  have hD0 (z : Vec m) : H (D z) + K z = 0 := by
    have hl : (fderiv ℝ G (0,0)) (z,0) = weightsCLM X z :=
      DFunLike.congr_fun (gradient_parameter_deriv hX.2 a w) z
    have hr : (fderiv ℝ G (0,0)) (0,D z) = H₀ (D z) := rfl
    have he0 : (z,D z) = (z,0) + (0,D z) := by simp
    have eq := hEq z
    change (fderiv ℝ G (0,0)) (z,D z) = 0 at eq
    rw [he0,map_add,hl,hr,add_comm] at eq
    have ht := congrArg (forgetStrongDual : (Q →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ Q) eq
    rw [map_add,map_zero] at ht
    exact ht
  obtain ⟨v,hRows⟩ := weight_rows hX hR hM502 hm hrank
  obtain ⟨b,hRank⟩ := branch_rank D.toLinearMap H K v hD0 hRows
  let pPts : Vec m → Points n := Q.subtypeL ∘ p
  have hPts0 : pPts 0 = 0 := by simp [pPts,hp0]
  have hPts : ContDiffAt ℝ 2 pPts 0 := Q.subtypeL.contDiff.contDiffAt.comp 0 hp
  have hD : HasFDerivAt p D 0 := (hp.differentiableAt (by norm_num)).hasFDerivAt
  have hPtsD : HasFDerivAt pPts (Q.subtypeL.comp D) 0 :=
    Q.subtypeL.hasFDerivAt.comp 0 hD
  have hPtsRank : LinearIndependent ℝ (fun i => fderiv ℝ pPts 0 (b i)) := by
    rw [hPtsD.fderiv]
    exact hRank.map' Q.subtype (LinearMap.ker_eq_bot.mpr Q.subtype_injective)
  have hLoc (ρ : ℝ) (hρ : 0 < ρ) := localization
    (m:=m) hM203 hM204 hn hk hw hf' hreg.1 hR hρ
  have hGlobal := branch_global_of_local hX.2 hUnique hLoc
  have hMinEv := hGlobal.mono fun _ t => t.1
  have hFixed := branch_fixed hX.2 hp.continuousAt hp0 hUnique hMinEv
  have hpt : Tendsto p (𝓝 (0:Vec m)) (𝓝 (0:Q)) := by
    have h := hp.continuousAt
    change Tendsto p (𝓝 (0:Vec m)) (𝓝 (p 0)) at h
    rwa [hp0] at h
  have hConfig := hpt (normal_configuration hX)
  let e := normalChartHome hX.2 hR
  let b₀ : Vec m → ChartDomain X := fun z => ((0,p z),0)
  have hbCd : ContinuousAt b₀ 0 :=
    (continuousAt_const.prodMk hp.continuousAt).prodMk continuousAt_const
  have hb0 : b₀ 0 = 0 := by simp [b₀,hp0]
  have hbT : Tendsto b₀ (𝓝 (0:Vec m)) (𝓝 (0:ChartDomain X)) := by
    change Tendsto b₀ (𝓝 (0:Vec m)) (𝓝 (b₀ 0)) at hbCd
    rwa [hb0] at hbCd
  have hSource : ∀ᶠ z : Vec m in 𝓝 0, b₀ z ∈ e.source :=
    hbT (e.open_source.mem_nhds (source_zero hX.2 hR))
  have hNear : ∀ᶠ z : Vec m in 𝓝 0, ‖b₀ z‖ < 1 := by
    exact small_along (W:=Vec m) (N:=ChartDomain X) (b:=b₀) hbCd hb0
  have hNearbyInv : ∀ᶠ Y : Points n in 𝓝 X, ContDiffAt ℝ 3 e.symm Y :=
    (chart_inv_smooth hX.2 hR).eventually (by norm_num)
  have hmapT : Tendsto (normalMap X) (𝓝 (0:Q)) (𝓝 X) := by
    have h := (normal_smooth hX.2).continuous.continuousAt (x:=(0:Q))
    change Tendsto (normalMap X) (𝓝 (0:Q)) (𝓝 (normalMap X 0)) at h
    rwa [normal_zero] at h
  have hInvEv := (hmapT.comp hpt) hNearbyInv
  have hPosEv : ∀ᶠ z : Vec m in 𝓝 0, ∀ v : Q, v ≠ 0 → 0 < normalHess a w (z,p z) v v :=
    positive_along (W:=Vec m) (N:=Q) (g:=G) (normalGrad_smooth hX.2 a w)
      hp.continuousAt hp0 hH₀
  have hFinish : ∀ᶠ z : Vec m in 𝓝 0,
      fixedSlice X (pPts z) ∧ regularMin (withNodes f z) (onSlice X (pPts z)) := by
    filter_upwards [hFixed,hGlobal,hConfig,hSource,hNear,hInvEv,hPosEv,hRoot]
      with z hfix hglob hcfg hsource hnear hinv hpos hgrad
    let Y := normalMap X (p z)
    have hY : Configuration Y := hcfg
    have hN : Nondegenerate (shiftedKernel a w z) Y :=
      branch_nondegenerate hX.2 hR a w z (p z) hsource hnear hinv hgrad hpos
    have hMin : Minimum (dot (withNodes f z)) Y := by
      refine ⟨hY,?_⟩
      intro Z hZ
      rw [objective_agrees hf' hY,objective_agrees hf' hZ]
      exact add_le_add (le_refl _) (hglob.1 Z hZ.2)
    have hUniqueMin : UniqueMin (withNodes f z) Y := by
      refine ⟨hMin,?_⟩
      intro Z hZ
      have hLE := hZ.2 Y hY
      rw [objective_agrees hf' hZ.1,objective_agrees hf' hY] at hLE
      have hLE' := le_of_add_le_add_left hLE
      exact hglob.2 Z hZ.1.2 (fun W hW => hLE'.trans (hglob.1 W hW))
    have hNon : Nondegenerate (withNodes f z) Y := by
      intro u hut hur
      rw [secondVar_agreement (withNodes_agrees z hf')
        ((shiftedKernel_smooth a w z).of_le le_top) hY]
      exact hN u hut hur
    exact ⟨hfix,hUniqueMin,hNon⟩
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hFinish
  refine ⟨pPts,δ,hδ,hPts0,hPts,⟨b,hPtsRank⟩,?_⟩
  intro z hz
  have hy := hδ' (by simpa only [dist_zero_right] using hz)
  exact ⟨hy.1,fun _ => hy.2⟩

end Sphere.Proofs
