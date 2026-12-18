import SphereWork.M581.Quadratic
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks Filter Module
open scoped Topology BigOperators RealInnerProductSpace

noncomputable section

/- The finite edge sums and the two differentiations follow the method of
   rofmulc18k, M125 (#599), CC BY-NC 4.0. Here we work with a general C²
   curve and retain the acceleration term until applying stationarity. -/

def pathVel (γ : ℝ → Points 8) (t : ℝ) : Points 8 :=
  fun i => deriv (fun s => γ s i) t

def pathAcc (γ : ℝ → Points 8) : Points 8 :=
  fun i => deriv (fun t => pathVel γ t i) 0

def gramSecond (X u a : Points 8) (i j : Fin 8) : ℝ :=
  2*⟪u i,u j⟫ + edgeD X a i j

theorem path_deriv {γ : ℝ → Points 8} {t : ℝ} (hc : ContDiffAt ℝ 2 γ t) (i : Fin 8) :
    HasDerivAt (fun s => γ s i) (pathVel γ t i) t :=
  ((contDiffAt_pi.mp hc i).differentiableAt (by norm_num)).hasDerivAt

theorem velocity_deriv {γ : ℝ → Points 8} (hc : ContDiffAt ℝ 2 γ 0) (i : Fin 8) :
    HasDerivAt (fun t => pathVel γ t i) (pathAcc γ i) 0 := by
  have h := (contDiffAt_pi.mp hc i).derivWithin (m:=1) (by norm_num)
  exact (h.differentiableAt one_ne_zero).hasDerivAt

theorem gram_deriv {γ : ℝ → Points 8} {t : ℝ} (hc : ContDiffAt ℝ 2 γ t) (i j : Fin 8) :
    HasDerivAt (fun s => ⟪γ s i,γ s j⟫) (edgeD (γ t) (pathVel γ t) i j) t := by
  rw [edgeD,add_comm]
  exact HasDerivAt.inner ℝ (path_deriv hc i) (path_deriv hc j)

theorem gram_twice {γ : ℝ → Points 8} (hc : ContDiffAt ℝ 2 γ 0) (i j : Fin 8) :
    HasDerivAt (fun t => edgeD (γ t) (pathVel γ t) i j)
      (gramSecond (γ 0) (pathVel γ 0) (pathAcc γ) i j) 0 := by
  have h₁ := HasDerivAt.inner ℝ (velocity_deriv hc i) (path_deriv hc j)
  have h₂ := HasDerivAt.inner ℝ (path_deriv hc i) (velocity_deriv hc j)
  have h := h₁.add h₂
  unfold gramSecond edgeD
  have hh : ∀ a b c : ℝ, 2*a+(b+c) = (a+b)+(c+a) := by intros; ring
  rw [hh]
  exact h

theorem gram_constant {γ : ℝ → Points 8} {i j : Fin 8} {c : ℝ}
    (hc : ContDiffAt ℝ 2 γ 0) (he : ∀ᶠ t in 𝓝 (0:ℝ), ⟪γ t i,γ t j⟫ = c) :
    edgeD (γ 0) (pathVel γ 0) i j = 0 ∧
      gramSecond (γ 0) (pathVel γ 0) (pathAcc γ) i j = 0 := by
  have he' : (fun _ : ℝ => c) =ᶠ[𝓝 (0:ℝ)] fun t => ⟪γ t i,γ t j⟫ :=
    he.mono fun _ ht => ht.symm
  have hzero : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 (0:ℝ)]
      fun t => edgeD (γ t) (pathVel γ t) i j := by
    filter_upwards [hc.eventually (by norm_num),he'.deriv] with t ht hd
    exact ((hasDerivAt_const t c).deriv.symm.trans hd).trans (gram_deriv ht i j).deriv
  exact ⟨hzero.self_of_nhds.symm,((gram_twice hc i j).congr_of_eventuallyEq hzero).unique
    (hasDerivAt_const (0:ℝ) 0)⟩

theorem centered_deriv {γ : ℝ → Points 8} (hc : ContDiffAt ℝ 2 γ 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), Centered (γ t)) : Centered (pathVel γ 0) := by
  have hd : HasDerivAt (fun t => ∑ i, γ t i) (∑ i, pathVel γ 0 i) 0 :=
    HasDerivAt.fun_sum (fun i _ => path_deriv hc i)
  have h0 : (fun _ : ℝ => (0:E)) =ᶠ[𝓝 (0:ℝ)] fun t => ∑ i, γ t i := by
    filter_upwards [he] with t ht
    exact (show ∑ i, γ t i = 0 from ht).symm
  exact (hd.congr_of_eventuallyEq h0).unique (hasDerivAt_const (0:ℝ) 0)

theorem energy_deriv {γ : ℝ → Points 8} {t : ℝ} (hc : ContDiffAt ℝ 2 γ t)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    HasDerivAt (fun s => Energy (dot f) (γ s)) (firstVar f (γ t) (pathVel γ t)) t := by
  unfold Energy dot firstVar
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact ((hf.differentiable (by norm_num)) _).hasDerivAt.comp t (gram_deriv hc i j)

def secondAlong (f : ℝ → ℝ) (X u a : Points 8) (i j : Fin 8) :=
  iteratedDeriv 2 f ⟪X i,X j⟫ * edgeD X u i j ^ 2 + deriv f ⟪X i,X j⟫ * gramSecond X u a i j

private theorem twice_chain {f g h : ℝ → ℝ} {z : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : HasDerivAt g (h 0) 0) (hh : HasDerivAt h z 0) :
    HasDerivAt (fun t => deriv f (g t) * h t)
      (iteratedDeriv 2 f (g 0) * h 0 ^ 2 + deriv f (g 0) * z) 0 := by
  have hdf : HasDerivAt (deriv f) (iteratedDeriv 2 f (g 0)) (g 0) := by
    rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    have hc : ContDiffAt ℝ 1 (deriv f) (g 0) :=
      hf.contDiffAt.derivWithin (m:=1) (by norm_num)
    exact (hc.differentiableAt one_ne_zero).hasDerivAt
  have h₁ : HasDerivAt (fun t => deriv f (g t)) (iteratedDeriv 2 f (g 0) * h 0) 0 :=
    hdf.comp (0:ℝ) hg
  rw [sq,← mul_assoc]
  exact h₁.mul hh

theorem edge_twice {γ : ℝ → Points 8} (hc : ContDiffAt ℝ 2 γ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 8) :
    HasDerivAt (fun t => deriv f ⟪γ t i,γ t j⟫ * edgeD (γ t) (pathVel γ t) i j)
      (secondAlong f (γ 0) (pathVel γ 0) (pathAcc γ) i j) 0 :=
  twice_chain (g:=fun t => ⟪γ t i,γ t j⟫)
    (h:=fun t => edgeD (γ t) (pathVel γ t) i j) hf (gram_deriv hc i j) (gram_twice hc i j)

theorem energy_twice_along {γ : ℝ → Points 8} (hc : ContDiffAt ℝ 2 γ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    iteratedDeriv 2 (fun t => Energy (dot f) (γ t)) 0 =
      sumEdges (secondAlong f (γ 0) (pathVel γ 0) (pathAcc γ)) := by
  have he : deriv (fun t => Energy (dot f) (γ t)) =ᶠ[𝓝 (0:ℝ)]
      fun t => firstVar f (γ t) (pathVel γ t) := by
    filter_upwards [hc.eventually (by norm_num)] with t ht
    exact (energy_deriv ht hf).deriv
  have hd : HasDerivAt (fun t => firstVar f (γ t) (pathVel γ t))
      (sumEdges (secondAlong f (γ 0) (pathVel γ 0) (pathAcc γ))) 0 := by
    unfold firstVar sumEdges
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact edge_twice hc hf i j
  rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  exact (hd.congr_of_eventuallyEq he).deriv

end
end Sphere.Proofs.M581Work
