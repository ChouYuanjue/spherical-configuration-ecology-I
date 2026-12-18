import SphereWork.M505.Branch
import SphereWork.M505.Finite
import SphereWork.M505.Gram
import SphereWork.M505.RelativeOpen
import SphereAudit
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open Metric Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace Sphere.Proofs
open Sphere.Tasks M505Work

theorem verifiedM505 (hM501 : M501) (hM504 : M504) (hM128 : M128)
    (hM129 : M129) (hM201 : M201) : M505 := by
  classical
  intro n k d f X G L hn hf hreg htype hEdge hUpper
  have hMin : Minimum (dot f) X := hreg.1.1
  have hX : Configuration X := hMin.1
  have hFull := hM128 n hn X (realizes_of_finite (finite_of_spectrum_minimum hf hMin))
  obtain ⟨r,δ,hr,hδ,hChart,hCover⟩ := hM501 n X G L hX hFull htype
  let F := fixedSpace X
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  letI : MeasurableSpace (ShapeSpace n) := borel (ShapeSpace n)
  letI : BorelSpace (ShapeSpace n) := ⟨rfl⟩
  let φ : F → ShapeSpace n := shape ∘ sliceMap X
  let T := Shapes (fun Y : Points n => HasType Y G L)
  let V := ball (shape X) δ
  have hco : Continuous φ :=
    (shape_lipschitz (n:=n)).continuous.comp (slice_smooth hX).continuous
  have hp0 : φ 0 = shape X := by simp [φ,slice_zero]
  have hcfg (v : F) (hv : v ∈ ball (0:F) r) :
      Configuration (sliceMap X v) ∧ HasType (sliceMap X v) G L := by
    exact hChart v.val v.property (by simpa only [mem_ball,dist_zero_right,Submodule.norm_coe] using hv)
  obtain ⟨s,hs,hsr,C,hLower⟩ :=
    shape_slice_lower hX hFull hM129 hr (fun v hv => (hcfg v hv).1)
  have hsub : φ '' ball (0:F) s ⊆ T := by
    rintro _ ⟨v,hv,rfl⟩
    have hv' := hcfg v (ball_subset_ball hsr hv)
    exact ⟨sliceMap X v,hv'.1,hv'.2,rfl⟩
  have hDimE : (Module.finrank ℝ F : ENNReal) ≤ d :=
    (finrank_le_dimension isOpen_ball ⟨0,mem_ball_self hs⟩ hsub hLower).trans hUpper
  have hDim : Module.finrank ℝ F ≤ d := by exact_mod_cast hDimE
  obtain ⟨p,η,hη,p0,hp,hind,hpbranch⟩ :=
    hM504 n k (InnerValues X).ncard d f X hn hf hreg le_rfl hEdge
  let W := ball (0 : F) s ∩ φ ⁻¹' V
  have hW : W ∈ 𝓝 (0:F) :=
    inter_mem (ball_mem_nhds _ hs) (hco.continuousAt (by
      rw [hp0]; exact ball_mem_nhds _ hδ))
  obtain ⟨hd,S,hSo,hSn,hSW,hLift⟩ :=
    positive_branch hp p0 hη (fun w hw => (hpbranch w hw).1) hind hDim hW
  have hSr : S ⊆ ball (0:F) r := fun v hv => ball_subset_ball hsr (hSW hv).1
  have hSvt : φ '' S ⊆ V ∩ T := by
    rintro _ ⟨v,hv,rfl⟩
    have hw := hSW hv
    exact ⟨hw.2,hsub ⟨v,hw.1,rfl⟩⟩
  have hBack : ∀ y ∈ V ∩ T, ∃! v, v ∈ ball (0:F) r ∧ φ v = y := by
    intro y hy
    obtain ⟨Y,hY,hYT,hyY⟩ := hy.2
    have hyV : dist (shape X) (shape Y) < δ := by
      rw [dist_comm, ← hyY]
      exact hy.1
    obtain ⟨v,hv,huniq⟩ := hCover Y hY hYT hyV
    refine ⟨⟨v,hv.1⟩,⟨?_,?_⟩,?_⟩
    · rw [mem_ball,dist_zero_right]
      exact (Submodule.norm_coe (⟨v,hv.1⟩ : F)).ge.trans_lt hv.2.1
    · exact hv.2.2.symm.trans hyY.symm
    · intro u hu
      apply Subtype.ext
      refine huniq u.val ⟨u.property,?_,?_⟩
      · simpa only [mem_ball,dist_zero_right,Submodule.norm_coe] using hu.1
      · exact hyY.symm.trans hu.2.symm
  obtain ⟨A,hA⟩ := (slice_smooth hX).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:F) r) (isCompact_closedBall (0:F) r)
  have hC : LipschitzOnWith (1*A) φ (closedBall (0:F) r) :=
    (shape_lipschitz (n:=n)).comp_lipschitzOnWith hA
  change Module.finrank ℝ F = d at hd
  have hTU : dimH T ≤ (Module.finrank ℝ F : ENNReal) := by rw [hd]; exact hUpper
  obtain ⟨U,hU,hUT,hUd,hspan⟩ := relative_open_of_unique_chart hr hco hC
    isOpen_ball hSo hSn hSr hSvt hBack
    (fun v hv w hw => hLower v (hSW hv).1 w (hSW hw).1) hTU
  rw [hd] at hUd
  refine ⟨U,hU,hUT,hUd,?_⟩
  intro Y hY hYT hYU
  obtain ⟨v,hv,hvY⟩ := hspan ⟨hYU,⟨Y,hY,hYT,rfl⟩⟩
  obtain ⟨w,hw,hpos,hwv⟩ := hLift v hv
  have hfin : FiniteRealizable (sliceMap X v) := by
    apply finite_of_augmented_minimum hf hpos
    simpa only [sliceMap, ← hwv] using ((hpbranch w hw).2 hpos).1.1
  exact finite_of_shape_eq hY hvY.symm hfin

end Sphere.Proofs
