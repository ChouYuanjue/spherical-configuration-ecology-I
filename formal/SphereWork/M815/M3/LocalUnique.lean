import SphereWork.M815.M3.Basic
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks
open Sphere.Work.M815

namespace Sphere.Work.M815.M3

attribute [local fun_prop] ContDiffAt.sin ContDiffAt.cos ContDiffAt.arctan

abbrev MC := MultiCoord 5 0 1

/-! ## The linear identification `V6 ≃ MultiCoord 5 0 1` -/

def mcFun (v : V6) : MC :=
  (!₂[v 0, v 1, v 2, v 3, v 4], 0, !₂[v 5])

def mcInv (z : MC) : V6 :=
  !₂[z.1 0, z.1 1, z.1 2, z.1 3, z.1 4, z.2.2 0]

lemma mcInv_mcFun (v : V6) : mcInv (mcFun v) = v := by
  funext i
  fin_cases i <;> simp [mcInv, mcFun]

lemma mcFun_mcInv (z : MC) : mcFun (mcInv z) = z := by
  rcases z with ⟨x, y, w⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> simp [mcInv, mcFun]
  · funext i; fin_cases i
  · funext i; fin_cases i <;> simp [mcInv, mcFun]

noncomputable def mcLE : V6 ≃ₗ[ℝ] MC where
  toFun := mcFun
  invFun := mcInv
  map_add' := by
    intro v w
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; fin_cases i <;> simp [mcFun]
    · funext i; fin_cases i
    · funext i; fin_cases i <;> simp [mcFun]
  map_smul' := by
    intro c v
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; fin_cases i <;> simp [mcFun]
    · funext i; fin_cases i
    · funext i; fin_cases i <;> simp [mcFun]
  left_inv := mcInv_mcFun
  right_inv := mcFun_mcInv

noncomputable def mcEquiv : V6 ≃L[ℝ] MC := mcLE.toContinuousLinearEquiv

lemma mcEquiv_apply (v : V6) : mcEquiv v = mcFun v := rfl

def G : V6 → MC := fun r => mcEquiv (mm r)

noncomputable def DmmLE : V6 ≃ₗ[ℝ] V6 :=
  LinearEquiv.ofBijective (Dmm : V6 →ₗ[ℝ] V6)
    ⟨Dmm_injective, LinearMap.injective_iff_surjective.mp Dmm_injective⟩

noncomputable def DmmEquiv : V6 ≃L[ℝ] V6 := DmmLE.toContinuousLinearEquiv

noncomputable def G' : V6 ≃L[ℝ] MC := (DmmLE.trans mcLE).toContinuousLinearEquiv

lemma G'_apply (v : V6) : G' v = mcEquiv (Dmm v) := rfl
/-! ## Smoothness of `mm` and the inverse chart -/

lemma contDiff_mm : ContDiff ℝ ⊤ mm := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · simp only [mm_apply0]; fun_prop
  · simp only [mm_apply1]; fun_prop
  · simp only [mm_apply2]; fun_prop
  · simp only [mm_apply3]; fun_prop
  · simp only [mm_apply4]; fun_prop
  · simp only [mm_apply5]; fun_prop

lemma G_rawP : G rawP = 0 := by
  simp [G, mm_rawP]

lemma hasFDerivAt_G : HasFDerivAt G (G' : V6 →L[ℝ] MC) rawP := by
  have h1 : HasFDerivAt (fun v : V6 => mcEquiv v) (mcEquiv : V6 →L[ℝ] MC) (mm rawP) :=
    mcEquiv.hasFDerivAt
  have h2 := h1.comp rawP hasFDerivAt_mm
  have hder : (G' : V6 →L[ℝ] MC) = (mcEquiv : V6 →L[ℝ] MC).comp Dmm := by
    apply ContinuousLinearMap.ext
    intro v
    simpa using G'_apply v
  rw [hder]
  exact h2

lemma contDiffAt_G : ContDiffAt ℝ 2 G rawP := by
  have hcomp : ContDiff ℝ ⊤ G := mcEquiv.contDiff.comp contDiff_mm
  exact hcomp.contDiffAt.of_le le_top

noncomputable def chartInv : MC → V6 :=
  contDiffAt_G.localInverse hasFDerivAt_G (by norm_num : (2 : WithTop ℕ∞) ≠ 0)

lemma chartInv_zero : chartInv 0 = rawP := by
  have h := contDiffAt_G.localInverse_apply_image hasFDerivAt_G
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rw [G_rawP] at h
  exact h

lemma chartInv_smooth : ContDiffAt ℝ 2 chartInv 0 := by
  have h := contDiffAt_G.to_localInverse hasFDerivAt_G
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rwa [G_rawP] at h

lemma chartInv_left : ∀ᶠ r in 𝓝 rawP, chartInv (G r) = r := by
  have hstrict : HasStrictFDerivAt G (G' : V6 →L[ℝ] MC) rawP :=
    contDiffAt_G.hasStrictFDerivAt hasFDerivAt_G (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have h := hstrict.eventually_left_inverse
  have heq : chartInv = HasStrictFDerivAt.localInverse G G' rawP hstrict := by
    rfl
  rwa [heq]

lemma chartInv_right : ∀ᶠ z in 𝓝 (0 : MC), G (chartInv z) = z := by
  have hstrict : HasStrictFDerivAt G (G' : V6 →L[ℝ] MC) rawP :=
    contDiffAt_G.hasStrictFDerivAt hasFDerivAt_G (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have h := hstrict.eventually_right_inverse
  rw [G_rawP] at h
  have heq : chartInv = HasStrictFDerivAt.localInverse G G' rawP hstrict := rfl
  rwa [heq]

/-! ## Positivity of the three projection radii at `rawP` -/

lemma rawP_dom0_pos : 0 < 1 - rawP 0 ^ 2 - rawP 1 ^ 2 := by
  rw [rawP_0, rawP_1]
  have hs : (Real.sqrt 14) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 14 := Real.sqrt_nonneg 14
  have hle : Real.sqrt 14 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have he : 1 - (-((1 + Real.sqrt 14) / 6)) ^ 2 - (0 : ℝ) ^ 2 =
      (35 - 2 * Real.sqrt 14 - (Real.sqrt 14) ^ 2) / 36 := by ring
  rw [he, hs]
  nlinarith

lemma rawP_dom1_pos : 0 < 1 - rawP 2 ^ 2 - rawP 3 ^ 2 := by
  rw [rawP_2, rawP_3]
  have h14 : (Real.sqrt 14) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have h21 : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 14 := Real.sqrt_nonneg 14
  have he : 1 - ((Real.sqrt 14 - 2) / 12) ^ 2 - (-Real.sqrt 21 / 6) ^ 2 =
      (56 + 4 * Real.sqrt 14 - (Real.sqrt 14) ^ 2) / 144 -
        ((Real.sqrt 21) ^ 2 - 21) / 36 := by
    ring
  rw [he, h14, h21]
  norm_num
  linarith [Real.sqrt_nonneg 14]

lemma rawP_dom2_pos : 0 < 1 - rawP 4 ^ 2 - rawP 5 ^ 2 := by
  rw [rawP_4, rawP_5]
  have h14 : (Real.sqrt 14) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have h21 : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 14 := Real.sqrt_nonneg 14
  have he : 1 - ((Real.sqrt 14 - 2) / 12) ^ 2 - (Real.sqrt 21 / 6) ^ 2 =
      (56 + 4 * Real.sqrt 14 - (Real.sqrt 14) ^ 2) / 144 -
        ((Real.sqrt 21) ^ 2 - 21) / 36 := by
    ring
  rw [he, h14, h21]
  norm_num
  linarith [Real.sqrt_nonneg 14]

lemma contDiffAt_canon_coord (i : Fin 7) (k : Fin 3) :
    ContDiffAt ℝ 2 (fun r : V6 => canon r i k) rawP := by
  have hd0 : 1 - rawP 0 ^ 2 - rawP 1 ^ 2 ≠ 0 := ne_of_gt rawP_dom0_pos
  have hd1 : 1 - rawP 2 ^ 2 - rawP 3 ^ 2 ≠ 0 := ne_of_gt rawP_dom1_pos
  have hd2 : 1 - rawP 4 ^ 2 - rawP 5 ^ 2 ≠ 0 := ne_of_gt rawP_dom2_pos
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  all_goals
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      simp only [canon_zero, canon_one, canon_two, canon_three, canon_four, canon_five, canon_six,
        V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2, pairPoint, pairBack] <;>
      fun_prop (disch := assumption)

/-! ## The phase reparameterization `vfun` -/

def yfun (v : ℝ) : ℝ := V811.ay v 0

lemma yfun_zero : yfun 0 = 0 := by
  simpa [yfun, rawP, rawOfArc] using rawP_1

lemma hasStrictDerivAt_yfun :
    HasStrictDerivAt yfun (-2 * Real.sqrt 7 / 3) 0 := by
  have hang : HasStrictDerivAt (fun v : ℝ => V811.ang v 0) 2 0 := by
    have h0 : HasStrictDerivAt (fun v : ℝ => Real.arctan v) (1 / (1 + (0 : ℝ) ^ 2)) 0 :=
      Real.hasStrictDerivAt_arctan 0
    have h1 : HasStrictDerivAt (fun v : ℝ => 2 * Real.arctan v + Real.pi) 2 0 := by
      have h := (h0.const_mul (2 : ℝ)).add_const Real.pi
      convert h using 1
      norm_num
    have h2 : (fun v : ℝ => V811.ang v 0) = fun v => 2 * Real.arctan v + Real.pi := by
      funext v; simp only [V811.ang, Nat.cast_zero, zero_mul, add_zero]; ring
    rw [h2]
    exact h1
  have hsin : HasStrictDerivAt (fun v : ℝ => Real.sin (V811.ang v 0))
      (Real.cos (V811.ang 0 0) * 2) 0 :=
    (Real.hasStrictDerivAt_sin _).comp 0 hang
  have hscaled : HasStrictDerivAt (fun v : ℝ => Real.sqrt 7 / 3 * Real.sin (V811.ang v 0))
      (Real.sqrt 7 / 3 * (Real.cos (V811.ang 0 0) * 2)) 0 :=
    hsin.const_mul (Real.sqrt 7 / 3)
  have heq : (fun v : ℝ => Real.sqrt 7 / 3 * Real.sin (V811.ang v 0)) = yfun := by
    funext v
    simp only [yfun, V811.ay]
    ring
  rw [heq] at hscaled
  rw [V811.ang00] at hscaled
  convert hscaled using 1
  rw [Real.cos_pi]
  ring

noncomputable def smulLE (d : ℝ) (hd : d ≠ 0) : ℝ ≃ₗ[ℝ] ℝ where
  toFun x := d * x
  invFun y := d⁻¹ * y
  map_add' := by intro x y; ring
  map_smul' := by intro c x; simp only [RingHom.id_apply, smul_eq_mul]; ring
  left_inv := by intro x; field_simp [hd]
  right_inv := by intro y; field_simp [hd]

noncomputable def smulCLE (d : ℝ) (hd : d ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  (smulLE d hd).toContinuousLinearEquiv

lemma contDiffAt_yfun : ContDiffAt ℝ 2 yfun 0 := by
  unfold yfun V811.ay V811.ang
  simp only [Nat.cast_zero, zero_mul, add_zero]
  fun_prop

lemma hasFDerivAt_yfun :
    HasFDerivAt yfun ((smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)) : ℝ →L[ℝ] ℝ) 0 := by
  have h := hasStrictDerivAt_yfun.hasDerivAt.hasFDerivAt
  convert h using 1
  apply ContinuousLinearMap.ext
  intro x
  simp [smulCLE, smulLE, mul_comm]

noncomputable def vfun : ℝ → ℝ :=
  contDiffAt_yfun.localInverse hasFDerivAt_yfun (by norm_num : (2 : WithTop ℕ∞) ≠ 0)

lemma vfun_zero : vfun 0 = 0 := by
  have h := contDiffAt_yfun.localInverse_apply_image hasFDerivAt_yfun
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rw [yfun_zero] at h
  exact h

lemma contDiffAt_vfun : ContDiffAt ℝ 2 vfun 0 := by
  have h := contDiffAt_yfun.to_localInverse hasFDerivAt_yfun
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rwa [yfun_zero] at h

lemma vfun_left : ∀ᶠ v in 𝓝 (0 : ℝ), vfun (yfun v) = v := by
  have hstrict : HasStrictFDerivAt yfun
      ((smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)) : ℝ →L[ℝ] ℝ) 0 :=
    contDiffAt_yfun.hasStrictFDerivAt hasFDerivAt_yfun (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have h := hstrict.eventually_left_inverse
  have heq : vfun = HasStrictFDerivAt.localInverse yfun
      (smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)) 0 hstrict := rfl
  rwa [heq]

lemma vfun_right : ∀ᶠ y in 𝓝 (0 : ℝ), yfun (vfun y) = y := by
  have hstrict : HasStrictFDerivAt yfun
      ((smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)) : ℝ →L[ℝ] ℝ) 0 :=
    contDiffAt_yfun.hasStrictFDerivAt hasFDerivAt_yfun (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have h := hstrict.eventually_right_inverse
  rw [yfun_zero] at h
  have heq : vfun = HasStrictFDerivAt.localInverse yfun
      (smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)) 0 hstrict := rfl
  rwa [heq]

lemma deriv_vfun_zero : deriv vfun 0 ≠ 0 := by
  have hstrict : HasStrictFDerivAt yfun
      ((smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)) : ℝ →L[ℝ] ℝ) 0 :=
    contDiffAt_yfun.hasStrictFDerivAt hasFDerivAt_yfun (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have h := hstrict.to_localInverse
  have heq : vfun = HasStrictFDerivAt.localInverse yfun
      (smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)) 0 hstrict := rfl
  rw [heq]
  have h' : HasStrictFDerivAt
      (HasStrictFDerivAt.localInverse yfun
        (smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)) 0 hstrict)
      ((smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)).symm : ℝ →L[ℝ] ℝ) 0 := by
    simpa [yfun_zero] using h
  have hd : HasDerivAt (HasStrictFDerivAt.localInverse yfun
        (smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)) 0 hstrict)
      (((smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)).symm : ℝ →L[ℝ] ℝ) 1) 0 :=
    h'.hasFDerivAt.hasDerivAt
  rw [hd.deriv]
  have hval : (((smulCLE (-2 * Real.sqrt 7 / 3) (by positivity)).symm : ℝ →L[ℝ] ℝ) 1) =
      (-2 * Real.sqrt 7 / 3)⁻¹ := by
    simp [smulCLE, smulLE]
  rw [hval]
  positivity

/-! ## The free line in the moment chart -/

def freeMC (t : ℝ) : MC := (0, 0, fun _ : Fin 1 => t)

lemma continuous_rawOfArc : Continuous rawOfArc := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    simp only [rawOfArc, V811.ax, V811.ay, V811.ang] <;> fun_prop

lemma mcEquiv_mm_arc (v : ℝ) : mcEquiv (mm (rawOfArc v)) = freeMC (yfun v) := by
  rw [mm_arc]
  change mcFun ![0, 0, 0, 0, 0, V811.ay v 0] = freeMC (V811.ay v 0)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> simp [mcFun, freeMC]
  · funext i; fin_cases i
  · funext i; fin_cases i <;> simp [mcFun, freeMC, yfun]

lemma eventually_chartInv_freeMC :
    ∀ᶠ t in 𝓝 (0 : ℝ), chartInv (freeMC t) = rawOfArc (vfun t) := by
  have hv_cont : ContinuousAt vfun 0 := contDiffAt_vfun.continuousAt
  have hraw_cont : ContinuousAt rawOfArc 0 := continuous_rawOfArc.continuousAt
  have htend : Tendsto (fun t : ℝ => rawOfArc (vfun t)) (𝓝 0) (𝓝 rawP) := by
    have hv_tend : Tendsto vfun (𝓝 0) (𝓝 0) := by
      simpa [vfun_zero] using hv_cont.tendsto
    have hraw_tend : Tendsto rawOfArc (𝓝 0) (𝓝 rawP) := by
      have h := continuous_rawOfArc.continuousAt (x := 0)
      simpa [rawP] using h.tendsto
    exact hraw_tend.comp hv_tend
  filter_upwards [vfun_right, htend.eventually chartInv_left] with t ht hleft
  have hG : G (rawOfArc (vfun t)) = freeMC t := by
    rw [G, mcEquiv_mm_arc, ht]
  rw [← hG]
  exact hleft

lemma freeMC_eq_smul {y : Vec 1} (t : ℝ) :
    t • (0, 0, y) = freeMC (t * y 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> simp [freeMC]
  · funext i; fin_cases i
  · funext i; fin_cases i <;> simp [freeMC]

/-! ## Directional derivatives via lines -/

lemma fderiv_apply_eq_deriv_line {P : MC → ℝ} (hP : DifferentiableAt ℝ P 0) (w : MC) :
    fderiv ℝ P 0 w = deriv (P ∘ fun t : ℝ => t • w) 0 := by
  have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
  have hline : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hfd : HasFDerivAt P (fderiv ℝ P 0) ((0 : ℝ) • w) := by
    rw [h0w]; exact hP.hasFDerivAt
  have hcomp : HasDerivAt (P ∘ fun t : ℝ => t • w) (fderiv ℝ P 0 w) 0 := by
    have h := hfd.comp_hasDerivAt (x := 0) hline
    simpa [h0w] using h
  exact hcomp.deriv.symm

lemma hessAt_eq_iteratedDeriv_line {P : MC → ℝ} (hP : ContDiffAt ℝ 2 P 0) (w : MC) :
    hessAt P 0 w = iteratedDeriv 2 (P ∘ fun t : ℝ => t • w) 0 := by
  have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
  have hline_cont : ContDiffAt ℝ 2 (fun t : ℝ => t • w) 0 := by fun_prop
  have hP' : ContDiffAt ℝ 2 P ((0 : ℝ) • w) := by
    rw [h0w]; exact hP
  have hcomp0 := iteratedDeriv_vcomp_two (g := P) (f := fun t : ℝ => t • w) (x := 0)
    hP' hline_cont
  have hcomp : iteratedDeriv 2 (P ∘ fun t : ℝ => t • w) 0 =
      iteratedFDeriv ℝ 2 P 0 (fun _ : Fin 2 => deriv (fun t : ℝ => t • w) 0) +
        fderiv ℝ P 0 (iteratedDeriv 2 (fun t : ℝ => t • w) 0) := by
    simpa [h0w] using hcomp0
  have hd : deriv (fun t : ℝ => t • w) 0 = w := by
    have hline : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    exact hline.deriv
  have hd2 : iteratedDeriv 2 (fun t : ℝ => t • w) 0 = 0 := by
    have hderiv : deriv (fun t : ℝ => t • w) = fun _ => w := by
      funext t
      simpa using ((hasDerivAt_id t).smul_const w).deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hderiv, iteratedDeriv_one]
    exact deriv_const 0 w
  have hcomp' : iteratedDeriv 2 (P ∘ fun t : ℝ => t • w) 0 =
      iteratedFDeriv ℝ 2 P 0 (fun _ : Fin 2 => w) := by
    rw [hcomp, hd, hd2]
    simp
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) P 0 (fun _ : Fin 2 => w)
  calc hessAt P 0 w = iteratedFDeriv ℝ 2 P 0 (fun _ : Fin 2 => w) := by
        rw [hessAt, h2]
    _ = iteratedDeriv 2 (P ∘ fun t : ℝ => t • w) 0 := hcomp'.symm

/-! ## Smoothness of the energy in the chart -/

lemma contDiffAt_inner_canon (i j : Fin 7) :
    ContDiffAt ℝ 2 (fun r : V6 => ⟪canon r i, canon r j⟫) rawP := by
  have hsum : (fun r : V6 => ⟪canon r i, canon r j⟫) =
      fun r => ∑ k : Fin 3, canon r i k * canon r j k := by
    funext r
    rw [V811.ip]
    simp [Fin.sum_univ_three]
  rw [hsum]
  apply ContDiffAt.sum
  intro k _
  exact (contDiffAt_canon_coord i k).mul (contDiffAt_canon_coord j k)

lemma contDiffAt_energy_canon (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F) :
    ContDiffAt ℝ 2 (fun r : V6 => Energy (dot F) (canon r)) rawP := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  unfold Energy dot
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact hF2.contDiffAt.comp rawP (contDiffAt_inner_canon i j)

def Pz (F : ℝ → ℝ) (z : MC) : ℝ :=
  Energy (dot F) (canon (chartInv z))

lemma contDiffAt_Pz (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F) :
    ContDiffAt ℝ 2 (Pz F) 0 := by
  have h1 : ContDiffAt ℝ 2 (fun r : V6 => Energy (dot F) (canon r)) (chartInv 0) := by
    rw [chartInv_zero]
    exact contDiffAt_energy_canon F hF
  have h2 : ContDiffAt ℝ 2 chartInv 0 := chartInv_smooth
  exact h1.comp 0 h2

lemma eventually_Pz_freeMC (F : ℝ → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      Pz F (freeMC t) = Energy (dot F) (designArc (vfun t)) := by
  filter_upwards [eventually_chartInv_freeMC] with t ht
  simp [Pz, ht, canon_arc]

/-! ## Derivatives of `Pz` in the free direction -/

abbrev Earc (F : ℝ → ℝ) (v : ℝ) : ℝ := Energy (dot F) (designArc v)

lemma contDiffAt_scaledVfun (c : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ => vfun (t * c)) 0 := by
  have hlin : ContDiffAt ℝ 2 (fun t : ℝ => t * c) 0 := by fun_prop
  have hv : ContDiffAt ℝ 2 vfun ((0 : ℝ) * c) := by
    simpa using contDiffAt_vfun
  exact hv.comp 0 hlin

lemma deriv_scaledVfun (c : ℝ) :
    deriv (fun t : ℝ => vfun (t * c)) 0 = deriv vfun 0 * c := by
  have hv : DifferentiableAt ℝ vfun ((fun t : ℝ => t * c) 0) := by
    have h := contDiffAt_vfun.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    simpa using h
  have hlin : DifferentiableAt ℝ (fun t : ℝ => t * c) 0 := by fun_prop
  have hcomp := deriv_comp (h := fun t : ℝ => t * c) (h₂ := vfun) (x := 0) hv hlin
  have hlin_deriv : deriv (fun t : ℝ => t * c) 0 = c := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).deriv
  simpa [Function.comp_def, hlin_deriv] using hcomp

lemma deriv_Pz_line (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F) (y : Vec 1) :
    deriv (Pz F ∘ fun t : ℝ => t • (0, 0, y)) 0 = 0 := by
  have heq : (Pz F ∘ fun t : ℝ => t • (0, 0, y)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => Earc F (vfun (t * y 0)) := by
    have hlim : Tendsto (fun t : ℝ => t * y 0) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0)).mul
        (tendsto_const_nhds (x := y 0)))
    filter_upwards [hlim.eventually (eventually_Pz_freeMC F)] with t ht
    change Pz F (t • (0, 0, y)) = Earc F (vfun (t * y 0))
    rw [freeMC_eq_smul]
    exact ht
  rw [heq.deriv_eq]
  have hVd : DifferentiableAt ℝ (fun t : ℝ => vfun (t * y 0)) 0 := by
    have hlin : DifferentiableAt ℝ (fun t : ℝ => t * y 0) 0 := by fun_prop
    have hv : DifferentiableAt ℝ vfun ((fun t : ℝ => t * y 0) 0) := by
      have h := contDiffAt_vfun.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
      simpa using h
    exact hv.comp 0 hlin
  have hEd : DifferentiableAt ℝ (Earc F) (vfun ((0 : ℝ) * y 0)) := by
    have hv0 : vfun ((0 : ℝ) * y 0) = 0 := by rw [zero_mul, vfun_zero]
    rw [hv0]
    exact (arc_energy_smooth_at_zero F hF).differentiableAt (by norm_num)
  have hcomp := deriv_comp (h := fun t : ℝ => vfun (t * y 0)) (h₂ := Earc F) (x := 0) hEd hVd
  have hcomp' : deriv (fun t : ℝ => Earc F (vfun (t * y 0))) 0 =
      deriv (Earc F) 0 * deriv (fun t : ℝ => vfun (t * y 0)) 0 := by
    simpa [Function.comp_def, vfun_zero] using hcomp
  rw [hcomp', arc_energy_deriv_zero F hF, zero_mul]

lemma iteratedDeriv_Pz_line (hM814 : M814) (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F)
    (hpos3 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < iteratedDeriv 3 F t) (y : Vec 1) :
    iteratedDeriv 2 (Pz F ∘ fun t : ℝ => t • (0, 0, y)) 0 =
      iteratedDeriv 2 (Earc F) 0 * (deriv vfun 0 * y 0) ^ 2 := by
  have heq : (Pz F ∘ fun t : ℝ => t • (0, 0, y)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => Earc F (vfun (t * y 0)) := by
    have hlim : Tendsto (fun t : ℝ => t * y 0) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0)).mul
        (tendsto_const_nhds (x := y 0)))
    filter_upwards [hlim.eventually (eventually_Pz_freeMC F)] with t ht
    change Pz F (t • (0, 0, y)) = Earc F (vfun (t * y 0))
    rw [freeMC_eq_smul]
    exact ht
  rw [heq.iteratedDeriv_eq 2]
  have hE : ContDiffAt ℝ 2 (Earc F) 0 := arc_energy_smooth_at_zero F hF
  have hV : ContDiffAt ℝ 2 (fun t : ℝ => vfun (t * y 0)) 0 := contDiffAt_scaledVfun (y 0)
  have hE' : ContDiffAt ℝ 2 (Earc F) (vfun ((0 : ℝ) * y 0)) := by
    have hv0 : vfun ((0 : ℝ) * y 0) = 0 := by rw [zero_mul, vfun_zero]
    rw [hv0]; exact hE
  have hcomp := iteratedDeriv_comp_two (g := Earc F) (f := fun t : ℝ => vfun (t * y 0))
    (x := 0) hE' hV
  have hcomp' : iteratedDeriv 2 (fun t : ℝ => Earc F (vfun (t * y 0))) 0 =
      iteratedDeriv 2 (Earc F) 0 * deriv (fun t : ℝ => vfun (t * y 0)) 0 ^ 2 +
        deriv (Earc F) 0 * iteratedDeriv 2 (fun t : ℝ => vfun (t * y 0)) 0 := by
    simpa [Function.comp_def, zero_mul, vfun_zero] using hcomp
  rw [hcomp', deriv_scaledVfun, arc_energy_deriv_zero F hF]
  ring

lemma fderiv_Pz_free (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F) (y : Vec 1) :
    fderiv ℝ (Pz F) 0 (0, 0, y) = 0 := by
  rw [fderiv_apply_eq_deriv_line ((contDiffAt_Pz F hF).differentiableAt (by norm_num)) (0, 0, y)]
  exact deriv_Pz_line F hF y

lemma hessAt_Pz_free (hM814 : M814) (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F)
    (hpos3 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < iteratedDeriv 3 F t)
    {y : Vec 1} (hy : y ≠ 0) :
    0 < hessAt (Pz F) 0 (0, 0, y) := by
  rw [hessAt_eq_iteratedDeriv_line (contDiffAt_Pz F hF) (0, 0, y)]
  rw [iteratedDeriv_Pz_line hM814 F hF hpos3 y]
  have hEpos : 0 < iteratedDeriv 2 (Earc F) 0 := hM814.2.2 F hF hpos3
  have hc : y 0 ≠ 0 := by
    intro h0
    apply hy
    funext i
    fin_cases i
    simpa using h0
  have hprod : deriv vfun 0 * y 0 ≠ 0 := mul_ne_zero deriv_vfun_zero hc
  exact mul_pos hEpos (sq_pos_of_ne_zero hprod)

end Sphere.Work.M815.M3
