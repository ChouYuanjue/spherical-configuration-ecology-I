import SphereWork.M505.SliceLinear
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Metric Filter Set
open scoped Topology
namespace Sphere.Proofs.M505Work
open Sphere.Tasks

/-- An open subset inside the image of the positive weights admits no loss of
dimension: at the origin the derivative is onto the fixed tangent space, and
an implicit-function chart is open on a neighborhood of the origin. -/
theorem positive_branch {n m d : ℕ} {X : Points n}
    {p : Vec m → Points n} (hp : ContDiffAt ℝ 2 p 0) (h0 : p 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) (hf : ∀ w, ‖w‖ < δ → fixedSlice X (p w))
    (hInd : ∃ b : Fin d → Vec m, LinearIndependent ℝ (fun i => fderiv ℝ p 0 (b i)))
    (hDim : Module.finrank ℝ (fixedSpace X) ≤ d)
    {W : Set (fixedSpace X)} (hW : W ∈ 𝓝 0) :
    Module.finrank ℝ (fixedSpace X) = d ∧
      ∃ S : Set (fixedSpace X), IsOpen S ∧ S.Nonempty ∧ S ⊆ W ∧
        ∀ v ∈ S, ∃ w : Vec m, ‖w‖ < δ ∧ (∀ i, 0 < w i) ∧ p w = v.val := by
  classical
  let F := fixedSpace X
  obtain ⟨L, hL⟩ := F.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P := L.toContinuousLinearMap
  let q : Vec m → F := P ∘ p
  have q0 : q 0 = 0 := by simp [q,h0]
  have hval (w : Vec m) (hw : ‖w‖ < δ) : (q w).val = p w := by
    let z : F := ⟨p w,hf w hw⟩
    have hz : P (p w) = z := DFunLike.congr_fun hL z
    exact congrArg Subtype.val hz
  have ev : F.subtypeL ∘ q =ᶠ[𝓝 0] p := by
    filter_upwards [ball_mem_nhds (0 : Vec m) hδ] with w hw
    exact hval w (by simpa only [mem_ball,dist_zero_right] using hw)
  have hq : ContDiffAt ℝ 2 q 0 := P.contDiff.contDiffAt.comp 0 hp
  let D := fderiv ℝ q 0
  have hD : HasFDerivAt q D 0 := (hq.differentiableAt (by norm_num)).hasFDerivAt
  have hD' : HasFDerivAt (F.subtypeL ∘ q) (F.subtypeL.comp D) 0 :=
    F.subtypeL.hasFDerivAt.comp 0 hD
  have hcomp : fderiv ℝ p 0 = F.subtypeL.comp D :=
    (hD'.congr_of_eventuallyEq ev.symm).fderiv
  obtain ⟨b,hb⟩ := hInd
  have hi : LinearIndependent ℝ (fun i => D (b i)) := by
    apply LinearIndependent.of_comp F.subtype
    change LinearIndependent ℝ (fun i => (D (b i)).val)
    simpa only [hcomp,Function.comp_apply,ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply,Submodule.subtype_apply] using hb
  have hd : Module.finrank ℝ F = d := le_antisymm hDim
    (by simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank)
  have hSpan : Submodule.span ℝ (range (fun i => D (b i))) = ⊤ :=
    hi.span_eq_top_of_card_eq_finrank' (by simp only [Fintype.card_fin, hd])
  have hsurj : D.toLinearMap.range = ⊤ := top_unique <| calc
    ⊤ = Submodule.span ℝ (range (fun i => D (b i))) := hSpan.symm
    _ ≤ D.toLinearMap.range := Submodule.span_le.mpr <| by
      rintro _ ⟨i,rfl⟩
      exact ⟨b i,rfl⟩
  have hStrict : HasStrictFDerivAt q D 0 := hq.hasStrictFDerivAt hD (by norm_num)
  let e := hStrict.implicitToOpenPartialHomeomorph q D hsurj
  have he : (0 : Vec m) ∈ e.source :=
    hStrict.mem_implicitToOpenPartialHomeomorph_source hsurj
  have hfst (w : Vec m) : (e w).1 = q w :=
    hStrict.implicitToOpenPartialHomeomorph_fst hsurj w
  have hN : {w : Vec m | q w ∈ W} ∈ 𝓝 0 :=
    hq.continuousAt (by simpa only [q0] using hW)
  have hNb : ∀ᶠ w : Vec m in 𝓝 0, w ∈ e.source ∧ ‖w‖ < δ ∧ q w ∈ W := by
    filter_upwards [e.open_source.mem_nhds he,ball_mem_nhds (0 : Vec m) hδ,hN]
      with w h₁ h₂ h₃
    exact ⟨h₁,by simpa only [mem_ball,dist_zero_right] using h₂,h₃⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.eventually_nhds_iff.mp hNb
  let Q : Set (Vec m) := {w | ∀ i, 0 < w i}
  have hQ : IsOpen Q := by
    have heq : Q = ⋂ i : Fin m, (fun w : Vec m => w i) ⁻¹' Ioi (0:ℝ) := by
      ext w
      simp [Q]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  let A := ball (0 : Vec m) ε ∩ Q
  have hA : IsOpen A := isOpen_ball.inter hQ
  have hAs : A ⊆ e.source := fun _ hw => (hsub hw.1).1
  have hAn : A.Nonempty := by
    let w : Vec m := fun _ => ε/2
    have hw : ‖w‖ ≤ ε/2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ => by
      change ‖ε/2‖ ≤ ε/2
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact ⟨w,by rw [mem_ball,dist_zero_right]; linarith,fun _ => by change 0 < ε/2; positivity⟩
  let S := Prod.fst '' (e '' A)
  have hS : IsOpen S := isOpenMap_fst _ (e.isOpen_image_of_subset_source hA hAs)
  have hSn : S.Nonempty := (hAn.image e).image Prod.fst
  have hLift (v : F) (hv : v ∈ S) : ∃ w ∈ A, q w = v := by
    obtain ⟨_,⟨w,hw,rfl⟩,hv⟩ := hv
    exact ⟨w,hw,(hfst w).symm.trans hv⟩
  refine ⟨hd,S,hS,hSn,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := hLift v hv
    exact (hsub hw.1).2.2
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := hLift v hv
    have h := (hsub hw.1).2.1
    exact ⟨w,h,hw.2,(hval w h).symm⟩

end Sphere.Proofs.M505Work
