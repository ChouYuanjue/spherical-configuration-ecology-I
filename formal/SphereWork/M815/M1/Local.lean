import SphereWork.M815.D2Chart
import SphereWork.M815.M1.Limit
import SphereWork.M815.M1.Group
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

/-! ## The local chart inverse of `mm` near the reference point -/

lemma mm_contDiff : ContDiff ℝ ⊤ mm := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [mm] <;> fun_prop

noncomputable def mmEquiv : V6 ≃L[ℝ] V6 :=
  (LinearEquiv.ofBijective Dmm.toLinearMap
    ⟨Dmm_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp : Module.finrank ℝ V6 = Module.finrank ℝ V6)).mp Dmm_injective⟩).toContinuousLinearEquiv

lemma mmEquiv_coe : (mmEquiv : V6 →L[ℝ] V6) = Dmm := by
  rfl

lemma mm_hasFDerivAt_equiv : HasFDerivAt mm (mmEquiv : V6 →L[ℝ] V6) rawP := by
  rw [mmEquiv_coe]
  exact hasFDerivAt_mm

lemma mmStrict : HasStrictFDerivAt mm (mmEquiv : V6 →L[ℝ] V6) rawP :=
  (mm_contDiff.contDiffAt (x := rawP)).hasStrictFDerivAt'
    mm_hasFDerivAt_equiv (by simp)

noncomputable def zinv : V6 → V6 :=
  (mm_contDiff.contDiffAt (x := rawP)).localInverse
    (f := mm) (f' := mmEquiv) mm_hasFDerivAt_equiv (by simp)

lemma zinv_eq_strict : zinv = mmStrict.localInverse mm mmEquiv rawP := rfl

lemma zinv_contDiffAt : ContDiffAt ℝ ⊤ zinv 0 := by
  have h := (mm_contDiff.contDiffAt (x := rawP)).to_localInverse
    (f := mm) (f' := mmEquiv) mm_hasFDerivAt_equiv (by simp)
  simpa [zinv, mm_rawP] using h

lemma zinv_zero : zinv 0 = rawP := by
  have h := (mm_contDiff.contDiffAt (x := rawP)).localInverse_apply_image
    (f := mm) (f' := mmEquiv) mm_hasFDerivAt_equiv (by simp)
  simpa [zinv, mm_rawP] using h

lemma mm_zinv_eventually : ∀ᶠ z in 𝓝 (0 : V6), mm (zinv z) = z := by
  have h2 := mmStrict.eventually_right_inverse
  simpa [zinv_eq_strict, mm_rawP] using h2

lemma zinv_mm_eventually : ∀ᶠ r in 𝓝 rawP, zinv (mm r) = r := by
  have h2 := mmStrict.eventually_left_inverse
  simpa [zinv_eq_strict] using h2

lemma zinv_strictFDerivAt : HasStrictFDerivAt zinv
    (mmEquiv.symm : V6 →L[ℝ] V6) 0 := by
  have h2 := mmStrict.to_localInverse
  simpa [zinv_eq_strict, mm_rawP] using h2

lemma zinv_hasFDerivAt : HasFDerivAt zinv (mmEquiv.symm : V6 →L[ℝ] V6) 0 :=
  zinv_strictFDerivAt.hasFDerivAt

section canon_smooth

open scoped ContDiff

lemma rawP_rad0 : 1 - rawP 0 ^ 2 - rawP 1 ^ 2 ≠ 0 := by
  have h := V811.proj_lt 0 0
  simpa [rawP, rawOfArc] using sub_ne_zero.mpr (ne_of_gt (by linarith : 0 < 1 - V811.ax 0 0 ^ 2 - V811.ay 0 0 ^ 2))


lemma rawP_rad1 : 1 - rawP 2 ^ 2 - rawP 3 ^ 2 ≠ 0 := by
  have h := V811.proj_lt 0 1
  simpa [rawP, rawOfArc] using sub_ne_zero.mpr (ne_of_gt (by linarith : 0 < 1 - V811.ax 0 1 ^ 2 - V811.ay 0 1 ^ 2))

lemma rawP_rad2 : 1 - rawP 4 ^ 2 - rawP 5 ^ 2 ≠ 0 := by
  have h := V811.proj_lt 0 2
  simpa [rawP, rawOfArc] using sub_ne_zero.mpr (ne_of_gt (by linarith : 0 < 1 - V811.ax 0 2 ^ 2 - V811.ay 0 2 ^ 2))

lemma canon_contDiffAt_rawP : ContDiffAt ℝ ⊤ canon rawP := by
  apply contDiffAt_pi.mpr
  intro i
  apply (contDiffAt_piLp 2).mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [canon, pairPoint, pairBack, xyz] <;>
    fun_prop (disch := simp_all [rawP_rad0, rawP_rad1, rawP_rad2])


lemma energy_canon_contDiffAt (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) :
    ContDiffAt ℝ 2 (fun r : V6 => Energy (dot F) (canon r)) rawP := by
  have ha : ContDiffAt ℝ 2 canon rawP := canon_contDiffAt_rawP.of_le (by norm_num)
  have hterm (i j : Fin 7) :
      ContDiffAt ℝ 2 (fun r : V6 => F ⟪canon r i, canon r j⟫) rawP := by
    have hi := (contDiffAt_pi.mp ha i).inner ℝ (contDiffAt_pi.mp ha j)
    exact hF.contDiffAt.comp rawP hi
  unfold Energy dot
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact hterm i j

lemma Pfun_contDiffAt (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) :
    ContDiffAt ℝ 2 (fun z : V6 => Energy (dot F) (canon (zinv z))) 0 := by
  have hcan : ContDiffAt ℝ 2 (fun r : V6 => Energy (dot F) (canon r)) (zinv 0) := by
    rw [zinv_zero]; exact energy_canon_contDiffAt F hF
  have hz : ContDiffAt ℝ 2 zinv 0 := zinv_contDiffAt.of_le (by norm_num)
  simpa [Function.comp_def] using hcan.comp (0 : V6) hz

def ay0 (v : ℝ) : ℝ := V811.ay v 0

lemma ay0_zero : ay0 0 = 0 := by
  simp [ay0, V811.ay, V811.ang, Real.sin_pi]

lemma ay0_hasDerivAt : HasDerivAt ay0 (-(2 * Real.sqrt 7 / 3)) 0 := by
  unfold ay0 V811.ay V811.ang
  have h1 : HasDerivAt (fun v : ℝ => 2 * Real.arctan v) (2 * (1 / (1 + (0 : ℝ) ^ 2))) 0 :=
    (Real.hasDerivAt_arctan 0).const_mul 2
  have h2 : HasDerivAt (fun v : ℝ => Real.pi + 2 * Real.arctan v + (0 : ℕ) * (2 * Real.pi / 3))
      (2 * (1 / (1 + (0 : ℝ) ^ 2))) 0 := by
    simpa using h1.const_add Real.pi
  have h3 := h2.sin
  have h4 := h3.const_mul (Real.sqrt 7 / 3)
  convert h4 using 1
  · ext v; ring
  · norm_num [Real.cos_pi]
    ring

attribute [local fun_prop] ContDiffAt.sin ContDiffAt.cos ContDiffAt.arctan

lemma ay0_contDiff : ContDiff ℝ ⊤ ay0 := by
  have h3 : ContDiff ℝ ⊤ (fun v : ℝ => Real.pi + 2 * Real.arctan v) :=
    contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have h4 : ContDiff ℝ ⊤ (fun v : ℝ => Real.sin (Real.pi + 2 * Real.arctan v)) :=
    Real.contDiff_sin.comp h3
  have h5 : ContDiff ℝ ⊤ (fun v : ℝ => Real.sqrt 7 * Real.sin (Real.pi + 2 * Real.arctan v)) :=
    contDiff_const.mul h4
  have h6 : ContDiff ℝ ⊤ (fun v : ℝ =>
      Real.sqrt 7 * Real.sin (Real.pi + 2 * Real.arctan v) / 3) := h5.div_const 3
  have heq : ay0 = fun v : ℝ => Real.sqrt 7 * Real.sin (Real.pi + 2 * Real.arctan v) / 3 := by
    funext v
    unfold ay0 V811.ay V811.ang
    simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [heq]
  exact h6

lemma ay0_contDiffAt : ContDiffAt ℝ ⊤ ay0 0 := ay0_contDiff.contDiffAt

noncomputable def scalarEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  let L : ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun x => c * x
      map_add' := by intro x y; ring
      map_smul' := by intro a x; simp only [RingHom.id_apply]; ring }
  have hbij : Function.Bijective L := by
    constructor
    · intro x y h
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at h
      exact mul_left_cancel₀ hc h
    · intro y
      refine ⟨y / c, ?_⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      field_simp
  (LinearEquiv.ofBijective L hbij).toContinuousLinearEquiv

lemma scalarEquiv_apply (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    scalarEquiv c hc x = c * x := rfl

lemma ay0_deriv_ne : (-(2 * Real.sqrt 7 / 3) : ℝ) ≠ 0 := by
  have h : (2 * Real.sqrt 7 / 3 : ℝ) ≠ 0 := by positivity
  exact neg_ne_zero.mpr h

lemma ay0_hasFDerivAt_equiv : HasFDerivAt ay0 (scalarEquiv (-(2 * Real.sqrt 7 / 3)) ay0_deriv_ne : ℝ →L[ℝ] ℝ) 0 := by
  have h := ay0_hasDerivAt.hasFDerivAt
  convert h using 1
  ext x
  simp [scalarEquiv_apply]

noncomputable def hInv : ℝ → ℝ :=
  (ay0_contDiff.contDiffAt (x := 0)).localInverse
    (f := ay0) (f' := scalarEquiv (-(2 * Real.sqrt 7 / 3)) ay0_deriv_ne)
    ay0_hasFDerivAt_equiv (by simp)

lemma hInv_contDiffAt : ContDiffAt ℝ ⊤ hInv 0 := by
  have h := (ay0_contDiff.contDiffAt (x := 0)).to_localInverse
    (f := ay0) (f' := scalarEquiv (-(2 * Real.sqrt 7 / 3)) ay0_deriv_ne)
    ay0_hasFDerivAt_equiv (by simp)
  simpa [hInv, ay0_zero] using h

lemma hInv_zero : hInv 0 = 0 := by
  have h := (ay0_contDiff.contDiffAt (x := 0)).localInverse_apply_image
    (f := ay0) (f' := scalarEquiv (-(2 * Real.sqrt 7 / 3)) ay0_deriv_ne)
    ay0_hasFDerivAt_equiv (by simp)
  simpa [hInv, ay0_zero] using h

lemma ay0_strict : HasStrictFDerivAt ay0
    (scalarEquiv (-(2 * Real.sqrt 7 / 3)) ay0_deriv_ne : ℝ →L[ℝ] ℝ) 0 :=
  (ay0_contDiff.contDiffAt (x := 0)).hasStrictFDerivAt' ay0_hasFDerivAt_equiv (by simp)

lemma hInv_eq_strict : hInv = ay0_strict.localInverse ay0
    (scalarEquiv (-(2 * Real.sqrt 7 / 3)) ay0_deriv_ne) 0 := rfl

lemma ay0_hInv_eventually : ∀ᶠ t in 𝓝 (0 : ℝ), ay0 (hInv t) = t := by
  have h2 := ay0_strict.eventually_right_inverse
  simpa [hInv_eq_strict, ay0_zero] using h2

lemma hInv_ay0_eventually : ∀ᶠ v in 𝓝 (0 : ℝ), hInv (ay0 v) = v := by
  have h2 := ay0_strict.eventually_left_inverse
  simpa [hInv_eq_strict] using h2

lemma hInv_hasDerivAt : HasDerivAt hInv (1 / (-(2 * Real.sqrt 7 / 3))) 0 := by
  have hdiff : DifferentiableAt ℝ hInv 0 := hInv_contDiffAt.differentiableAt (by simp)
  have hcomp : HasDerivAt (fun t => ay0 (hInv t))
      ((-(2 * Real.sqrt 7 / 3)) * deriv hInv 0) 0 := by
    have houter : HasDerivAt ay0 (-(2 * Real.sqrt 7 / 3)) (hInv 0) := by
      simpa [hInv_zero] using ay0_hasDerivAt
    have h := HasDerivAt.comp (x := (0 : ℝ)) houter hdiff.hasDerivAt
    simpa [Function.comp_def] using h
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have heq := hid.congr_of_eventuallyEq (ay0_hInv_eventually)
  have hmul : (-(2 * Real.sqrt 7 / 3)) * deriv hInv 0 = 1 := hcomp.unique heq
  have hd : deriv hInv 0 = 1 / (-(2 * Real.sqrt 7 / 3)) := by
    field_simp at hmul ⊢
    linarith
  rw [← hd]
  exact hdiff.hasDerivAt

def arcZ (t : ℝ) : V6 := ![0, 0, 0, 0, 0, t]

lemma mm_rawOfArc (v : ℝ) : mm (rawOfArc v) = arcZ (ay0 v) := by
  rw [mm_arc]
  rfl

lemma continuous_rawOfArc : Continuous rawOfArc := by
  unfold rawOfArc V811.ax V811.ay V811.ang
  fun_prop

lemma zinv_arcZ_eventually : ∀ᶠ t in 𝓝 (0 : ℝ), zinv (arcZ t) = rawOfArc (hInv t) := by
  have hraw : Tendsto (fun t : ℝ => rawOfArc (hInv t)) (𝓝 0) (𝓝 rawP) := by
    have hcont : Tendsto rawOfArc (𝓝 0) (𝓝 (rawOfArc 0)) :=
      continuous_rawOfArc.continuousAt.tendsto
    have ht : Tendsto hInv (𝓝 0) (𝓝 (0 : ℝ)) := by
      simpa [hInv_zero] using hInv_contDiffAt.continuousAt.tendsto
    have h1 := hcont.comp ht
    simpa [Function.comp_def, rawP] using h1
  have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), zinv (mm (rawOfArc (hInv t))) = rawOfArc (hInv t) :=
    hraw.eventually zinv_mm_eventually
  filter_upwards [hev1, ay0_hInv_eventually] with t ht1 ht2
  rw [mm_rawOfArc, ht2] at ht1
  exact ht1

section line_deriv

def eW : V6 := ![0, 0, 0, 0, 0, 1]

lemma arcZ_eq_smul (t : ℝ) : arcZ t = t • eW := by
  funext i; fin_cases i <;> simp [arcZ, eW]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma line_hasDerivAt_at {G : V6 → W} {t₀ : ℝ} {v : V6}
    (hG : DifferentiableAt ℝ G (t₀ • v)) :
    HasDerivAt (fun s : ℝ => G (s • v)) (fderiv ℝ G (t₀ • v) v) t₀ := by
  have hlin : HasFDerivAt (fun s : ℝ => s • v)
      (ContinuousLinearMap.toSpanSingleton ℝ v) t₀ :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
  have hcomp := hG.hasFDerivAt.comp t₀ hlin
  have hcomp' : HasFDerivAt (fun s : ℝ => G (s • v))
      ((fderiv ℝ G (t₀ • v)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)) t₀ := hcomp
  have hclm : ((fderiv ℝ G (t₀ • v)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)) =
      ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ G (t₀ • v) v) := by
    ext s
    simp [ContinuousLinearMap.comp_apply]
  rw [hclm] at hcomp'
  exact hasDerivAt_iff_hasFDerivAt.mpr hcomp'

lemma line_hasDerivAt_zero {G : V6 → W} (hG : DifferentiableAt ℝ G 0) (v : V6) :
    HasDerivAt (fun s : ℝ => G (s • v)) (fderiv ℝ G 0 v) 0 := by
  simpa using line_hasDerivAt_at (G := G) (t₀ := 0) (v := v) (by simpa using hG)

lemma line_deriv2_eq_hessAt {G : V6 → ℝ} (hG : ContDiffAt ℝ 2 G 0) (v : V6) :
    deriv (deriv (fun s : ℝ => G (s • v))) 0 = hessAt G 0 v := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 G (t • v) := by
    have h1 : ∀ᶠ x in 𝓝 (0 : V6), ContDiffAt ℝ 2 G x := by
      simpa using hG.eventually (by simp)
    have hlin : Tendsto (fun t : ℝ => t • v) (𝓝 (0:ℝ)) (𝓝 (0 : V6)) := by
      have hfun : (ContinuousLinearMap.toSpanSingleton ℝ v : ℝ → V6) = fun t => t • v := by
        funext t; rw [ContinuousLinearMap.toSpanSingleton_apply]
      rw [← hfun]
      simpa [ContinuousLinearMap.toSpanSingleton_apply] using
        (ContinuousLinearMap.toSpanSingleton ℝ v).continuous.tendsto (0 : ℝ)
    exact hlin.eventually h1
  have heq : deriv (fun s : ℝ => G (s • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => fderiv ℝ G (s • v) v := by
    filter_upwards [hev] with t ht
    exact (line_hasDerivAt_at (G := G) (t₀ := t) (v := v)
      (ht.differentiableAt (by norm_num))).deriv
  have hFdiff : DifferentiableAt ℝ (fderiv ℝ G) 0 := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ G) 0 := hG.fderiv_right (by norm_num)
    exact hfd.differentiableAt (by simp)
  have h2 := line_hasDerivAt_zero (G := fderiv ℝ G) hFdiff v
  have hconst : HasDerivAt (fun _ : ℝ => v) 0 0 := hasDerivAt_const (x := (0:ℝ)) v
  have happly := h2.clm_apply hconst
  have hderiv : deriv (fun s : ℝ => fderiv ℝ G (s • v) v) 0 =
      fderiv ℝ (fderiv ℝ G) 0 v v := by
    simpa using happly.deriv
  rw [heq.deriv_eq]
  simpa [hessAt] using hderiv

end line_deriv

abbrev Pfun (F : ℝ → ℝ) (z : V6) : ℝ := Energy (dot F) (canon (zinv z))
abbrev Earc (F : ℝ → ℝ) (v : ℝ) : ℝ := Energy (dot F) (designArc v)

lemma Pfun_line_eventually (F : ℝ → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Pfun F (t • eW) = Earc F (hInv t) := by
  filter_upwards [zinv_arcZ_eventually] with t ht
  unfold Pfun Earc
  rw [← arcZ_eq_smul t, ht, canon_arc]

lemma Pfun_contDiffAt' (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) :
    ContDiffAt ℝ 2 (Pfun F) 0 := by
  simpa [Pfun] using Pfun_contDiffAt F hF

lemma Pfun_deriv_eW_zero (hM814 : M814) {k : ℕ} (hk : 0 < k) (c : ℝ)
    (w lam : Fin k → ℝ) (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) :
    fderiv ℝ (Pfun (extF c w lam)) 0 eW = 0 := by
  let F := extF c w lam
  have hF3 : ContDiff ℝ 3 F := extF_contDiff3 c w lam
  have hF2 : ContDiff ℝ 2 F := extF_contDiff3 c w lam |>.of_le (by norm_num)
  have hP2 : ContDiffAt ℝ 2 (Pfun F) 0 := Pfun_contDiffAt' F hF2
  have hPdiff : DifferentiableAt ℝ (Pfun F) 0 := hP2.differentiableAt (by norm_num)
  have hQ1 : HasDerivAt (fun t : ℝ => Pfun F (t • eW))
      (fderiv ℝ (Pfun F) 0 eW) 0 := line_hasDerivAt_zero hPdiff eW
  -- derivative of the arc-energy side
  have hEarc2 : ContDiffAt ℝ 2 (Earc F) 0 := by
    simpa [Earc] using arc_energy_smooth_at_zero F hF3
  have hEarcDeriv : HasDerivAt (Earc F) 0 0 := by
    have hd := hEarc2.differentiableAt (by norm_num)
    have h0 : deriv (Earc F) 0 = 0 := by
      simpa [Earc] using arc_energy_deriv_zero F hF3
    have := hd.hasDerivAt
    rwa [h0] at this
  have houter : HasDerivAt (Earc F) 0 (hInv 0) := by
    simpa [hInv_zero] using hEarcDeriv
  have hcomp := HasDerivAt.comp (x := (0 : ℝ)) houter hInv_hasDerivAt
  have hQ2 : HasDerivAt (fun t : ℝ => Pfun F (t • eW)) 0 0 := by
    have hcomp' : HasDerivAt (fun t : ℝ => Earc F (hInv t)) (0 * (1 / (-(2 * Real.sqrt 7 / 3)))) 0 := by
      simpa [Function.comp_def] using hcomp
    have hcomp0 : HasDerivAt (fun t : ℝ => Earc F (hInv t)) 0 0 := by
      simpa using hcomp'
    have heq : (fun t : ℝ => Pfun F (t • eW)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => Earc F (hInv t) := Pfun_line_eventually F
    exact hcomp0.congr_of_eventuallyEq heq
  exact hQ1.unique hQ2

lemma Pfun_hess_eW_pos (hM814 : M814) {k : ℕ} (hk : 0 < k) (c : ℝ)
    (w lam : Fin k → ℝ) (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) :
    0 < hessAt (Pfun (extF c w lam)) 0 eW := by
  let F := extF c w lam
  have hF3 : ContDiff ℝ 3 F := extF_contDiff3 c w lam
  have hF2 : ContDiff ℝ 2 F := hF3.of_le (by norm_num)
  have hP2 : ContDiffAt ℝ 2 (Pfun F) 0 := Pfun_contDiffAt' F hF2
  have hline2 : deriv (deriv (fun t : ℝ => Pfun F (t • eW))) 0 =
      hessAt (Pfun F) 0 eW := line_deriv2_eq_hessAt hP2 eW
  have hEarc2 : ContDiffAt ℝ 2 (Earc F) 0 := by
    simpa [Earc] using arc_energy_smooth_at_zero F hF3
  have hInv2 : ContDiffAt ℝ 2 hInv 0 := hInv_contDiffAt.of_le (by simp)
  have hEarc2' : ContDiffAt ℝ 2 (Earc F) (hInv 0) := by
    simpa [hInv_zero] using hEarc2
  have hcomp := iteratedDeriv_scomp_two (g := Earc F) (f := hInv) (x := (0 : ℝ)) hEarc2' hInv2
  -- simplify the chain rule formula
  have hEarc_deriv0 : deriv (Earc F) 0 = 0 := by
    simpa [Earc] using arc_energy_deriv_zero F hF3
  have hEarc_curv : 0 < iteratedDeriv 2 (Earc F) 0 := by
    refine hM814.2.2 F hF3 ?_
    intro t ht
    exact iteratedDeriv_extF_pos hk c w lam hw hlam 3 (by norm_num) t
  have hInv_deriv_ne : deriv hInv 0 ≠ 0 := by
    rw [hInv_hasDerivAt.deriv]
    have h : (2 * Real.sqrt 7 / 3 : ℝ) ≠ 0 := by positivity
    simpa using div_ne_zero one_ne_zero (neg_ne_zero.mpr h)
  have hcomp' : iteratedDeriv 2 (fun t : ℝ => Earc F (hInv t)) 0 =
      (deriv hInv 0) ^ 2 * iteratedDeriv 2 (Earc F) 0 := by
    rw [show (fun t : ℝ => Earc F (hInv t)) = Earc F ∘ hInv from rfl, hcomp]
    simp [hInv_zero, hEarc_deriv0]
  have heq := Pfun_line_eventually F
  have heq2 : (fun t : ℝ => Pfun F (t • eW)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => Earc F (hInv t) := heq
  have hiter_eq := heq2.iteratedDeriv_eq 2
  have hiter_deriv : iteratedDeriv 2 (fun t : ℝ => Pfun F (t • eW)) 0 =
      deriv (deriv (fun t : ℝ => Pfun F (t • eW))) 0 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  change 0 < hessAt (Pfun F) 0 eW
  rw [← hline2, ← hiter_deriv, hiter_eq, hcomp']
  exact mul_pos (sq_pos_of_ne_zero hInv_deriv_ne) hEarc_curv

end canon_smooth

end Sphere.Work.M815
