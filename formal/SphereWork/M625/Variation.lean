import SphereWork.M625.Chart
import SphereWork.M625.InnerJet

/-!
# Second variation on an arbitrary analytic curve through a minimum

The tangential part of the acceleration contributes exactly a first
variation. The unit-vector constraint supplies the normal part.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


structure Arc (X v : V) (Y : ℝ → V) : Prop where
  start : Y 0 = X
  unit : ∀ t, UnitPoints (Y t)
  analytic : ∀ i, AnalyticAt ℝ (fun t => Y t i) 0
  velocity : ∀ i, HasDerivAt (fun t => Y t i) (v i) 0

def accel (Y : ℝ → V) : V := fun i => deriv (deriv (fun t => Y t i)) 0

def tangentAccel (X v : V) (Y : ℝ → V) : V :=
  fun i => accel Y i + ‖v i‖^2 • X i

theorem normal_arc {X v : V} (hx : UnitPoints X) (hv : Tangent X v) :
    Arc X ((2:ℝ) • v) (fun t : ℝ => normal X (t • v)) := by
  refine ⟨by simp [normal_zero],fun t => normal_unit hx ?_,?_,normal_velocity X v⟩
  · intro i
    simp [real_inner_smul_right,hv i]
  · intro i
    have h : AnalyticAt ℝ (fun t : ℝ => t • v) 0 := analyticAt_id.smul analyticAt_const
    exact ((pointCLM i).analyticAt _).comp ((normal_analytic X _).comp h)

def KernelAnalytic (f : ℝ → ℝ) (X : V) : Prop :=
  ∀ t ∈ InnerValues X, AnalyticAt ℝ f t

variable {X v : V} {Y : ℝ → V} {f : ℝ → ℝ}

theorem Arc.inner (h : Arc X v Y) (i j : I) :
    ScalarJet (fun t => ⟪Y t i,Y t j⟫) ⟪X i,X j⟫ (edgeD X v i j)
      (edgeD X (accel Y) i j + 2*⟪v i,v j⟫) :=
  inner_jet (h.analytic i) (h.analytic j) (congrFun h.start i) (congrFun h.start j)
    (h.velocity i) (h.velocity j)

theorem Arc.tangents (h : Arc X v Y) : Tangent X v ∧ Tangent X (tangentAccel X v Y) := by
  have he (i : I) : ⟪X i,v i⟫ = 0 ∧ ⟪X i,tangentAccel X v Y i⟫ = 0 := by
    have hg : (fun t => ⟪Y t i,Y t i⟫) = fun _ => (1:ℝ) := by
      funext t
      rw [real_inner_self_eq_norm_sq,h.unit t i,one_pow]
    have h₁ := (h.inner i i).first
    have h₂ := (h.inner i i).second
    rw [hg,deriv_const,edgeD,real_inner_comm (X i)] at h₁
    rw [hg,deriv_const',deriv_const,edgeD,real_inner_comm (X i),
      real_inner_self_eq_norm_sq] at h₂
    have hn : ‖X i‖ = 1 := h.start ▸ h.unit 0 i
    unfold tangentAccel
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    constructor <;> linarith
  exact ⟨fun i => (he i).1,fun i => (he i).2⟩

theorem Arc.energy (h : Arc X v Y) (hf : KernelAnalytic f X) :
    ScalarJet (fun t => Energy (dot f) (Y t)) (Energy (dot f) X) (firstVar f X v)
      (secondVar f X v + firstVar f X (tangentAccel X v Y)) := by
  let J := fun i : I => Finset.univ.filter (fun j : I => i < j)
  have hj (i j : I) (hij : j ∈ J i) :=
    (h.inner i j).comp (hf _ ⟨i,j,(Finset.mem_filter.mp hij).2,rfl⟩)
  have he := ScalarJet.sum Finset.univ (fun i _ => ScalarJet.sum (J i) (hj i))
  convert he using 1 <;> try rfl
  unfold secondVar firstVar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [edgeD,tangentAccel,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem Arc.stationary (h : Arc X v Y) (hf : KernelAnalytic f X) (hm : Minimum (dot f) X) :
    firstVar f X v = 0 := by
  have hc : Configuration (Y 0) := h.start.symm ▸ hm.1
  have ht : ContinuousAt Y 0 := continuousAt_pi.mpr fun i => (h.analytic i).continuousAt
  have hmin : IsLocalMin (fun t => Energy (dot f) (Y t)) 0 := by
    filter_upwards [config_near hc ht h.unit] with t hcfg
    change Energy (dot f) (Y 0) ≤ Energy (dot f) (Y t)
    rw [h.start]
    exact hm.2 _ hcfg
  exact (h.energy hf).first.symm.trans hmin.deriv_eq_zero

theorem minimum_stationary (hf : KernelAnalytic f X) (hm : Minimum (dot f) X) :
    Stationary f X := by
  intro v hv
  have h := (normal_arc hm.1.2 hv).stationary hf hm
  have he : firstVar f X ((2:ℝ) • v) = 2 * firstVar f X v := by
    simp only [firstVar,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [edgeD,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right]
    ring
  linarith

theorem Arc.variation (h : Arc X v Y) (hf : KernelAnalytic f X) (hm : Minimum (dot f) X) :
    deriv (deriv (fun t => Energy (dot f) (Y t))) 0 = secondVar f X v := by
  rw [(h.energy hf).second,minimum_stationary hf hm _ h.tangents.2,add_zero]

end
end Sphere.Proofs.M625
