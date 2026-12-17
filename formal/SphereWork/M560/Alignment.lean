import SphereTasks.Part5
import SphereFinite
import SphereAudit
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

/- The compact-orbit variation and exact constrained expansion are adapted from
   M616, CC BY-NC 4.0; the base configuration and cardinality vary here. -/
lemma nearest_horizontal {n : ℕ} (X Y : Points n) :
    ∃ Z ∈ Copies Y,
      (∀ W ∈ Copies Y, ∑ i, ‖Z i - X i‖ ^ 2 ≤ ∑ i, ‖W i - X i‖ ^ 2) ∧
      ∀ v, Rotational X v → ∑ i, ⟪(Z - X) i, v i⟫ = 0 := by
  classical
  let F (W : Points n) : ℝ := ∑ i, ‖W i - X i‖ ^ 2
  have hc : Continuous F :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).norm.pow _
  obtain ⟨Z, hZ, hmin⟩ := (copies_compact Y).exists_isMinOn ⟨Y, self_mem_copies Y⟩ hc.continuousOn
  refine ⟨Z, hZ, fun W hW => hmin hW, ?_⟩
  intro v
  rintro ⟨A, hskew, hv⟩
  let B : E →L[ℝ] E := A.toContinuousLinearMap
  have hB : star B = -B := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    simp only [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    change ⟪x, A y⟫ = -⟪A x, y⟫
    linarith only [hskew x y]
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hu (t : ℝ) : NormedSpace.exp (t • B) ∈ unitary (E →L[ℝ] E) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (by
      rw [star_smul, star_trivial, hB, smul_neg]))
  let Q (t : ℝ) : O := Unitary.linearIsometryEquiv ⟨_, hu t⟩
  let curve (t : ℝ) (i : Fin n) : E := (NormedSpace.exp (t • B)) (Z i)
  have hcurve (t : ℝ) : curve t ∈ Copies Y := by
    obtain ⟨P, σ, hP⟩ := hZ
    exact ⟨P.trans (Q t), σ, fun i => by
      change (NormedSpace.exp (t • B)) (Z i) = (NormedSpace.exp (t • B)) (P (Y (σ i)))
      rw [hP i]⟩
  have hex : NormedSpace.exp ((0 : ℝ) • B) = 1 := by
    rw [zero_smul ℝ B, NormedSpace.exp_zero]
  have hzero : curve 0 = Z := by
    funext i
    change (NormedSpace.exp ((0 : ℝ) • B)) (Z i) = Z i
    rw [hex]
    rfl
  have hd (i : Fin n) : HasDerivAt (fun t => curve t i) (B (Z i)) 0 := by
    have he : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) B 0 := by
      have h := hasDerivAt_exp_smul_const B (0 : ℝ)
      rw [hex, one_mul] at h
      exact h
    let ev := ContinuousLinearMap.apply ℝ E (Z i)
    simpa [curve, ev, Function.comp_def] using ev.hasFDerivAt.comp_hasDerivAt 0 he
  have hm : IsLocalMin (fun t => F (curve t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change F (curve 0) ≤ F (curve t)
    rw [hzero]
    exact hmin (hcurve t)
  have hderiv : HasDerivAt (fun t => F (curve t))
      (∑ i, 2 * ⟪Z i - X i, B (Z i)⟫) 0 := by
    unfold F
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [hzero] using ((hd i).sub_const (X i)).norm_sq
  have hg := hm.deriv_eq_zero
  rw [hderiv.deriv] at hg
  have he (i : Fin n) : ⟪Z i - X i, B (Z i)⟫ = ⟪(Z - X) i, v i⟫ := by
    change ⟪Z i - X i, A (Z i)⟫ = ⟪Z i - X i, v i⟫
    let w := Z i - X i
    have hh : ⟪w, A w⟫ = 0 := by
      have hs := hskew w w
      have heq : ⟪A w,w⟫ = ⟪w,A w⟫ := real_inner_comm _ _
      linarith only [hs, heq]
    rw [hv i]
    apply sub_eq_zero.mp
    simpa only [w, map_sub, inner_sub_right] using hh
  simp only [he, ← Finset.mul_sum] at hg
  exact (mul_eq_zero.mp hg).resolve_left (by norm_num)

def rem2 (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  iteratedDeriv 2 f a / 2 +
    (f b - (f a + (b-a)*deriv f a + (b-a)^2/2*iteratedDeriv 2 f a))/(b-a)^2

lemma rem2_eq (f : ℝ → ℝ) (a b : ℝ) :
    f b - f a = deriv f a * (b-a) + rem2 f a b * (b-a)^2 := by
  by_cases h : b=a
  · simp [h]
  · unfold rem2
    field_simp [sub_ne_zero.mpr h]
    ring

@[simp] lemma rem2_self (f : ℝ → ℝ) (a : ℝ) :
    rem2 f a a = iteratedDeriv 2 f a / 2 := by simp [rem2]

def edgeSloped {n : ℕ} (X v : Points n) (r : ℝ) (i j : Fin n) : ℝ :=
  edgeD X v i j + r * ⟪v i,v j⟫

def Qenergy {n : ℕ} (f : ℝ → ℝ) (X : Points n) (p : ℝ × Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    let d := edgeSloped X p.2 p.1 i j
    let a := ⟪X i,X j⟫
    2 * rem2 f a (a+p.1*d) * d^2 +
      deriv f a * (2*⟪p.2 i,p.2 j⟫ - a*(‖p.2 i‖^2+‖p.2 j‖^2))

lemma Qenergy_zero {n : ℕ} (f : ℝ → ℝ) (X v : Points n) :
    Qenergy f X (0,v) = secondVar f X v := by
  unfold Qenergy secondVar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [edgeSloped,zero_mul,add_zero,rem2_self]
  ring

lemma radial_unit {n : ℕ} {X v : Points n} (r : ℝ)
    (hX : UnitPoints X) (hY : UnitPoints (X+r•v)) (i : Fin n) :
    2*r*⟪X i,v i⟫ + r^2*‖v i‖^2 = 0 := by
  have hh := congrArg (fun x : ℝ => x^2) (hY i)
  simp only [Pi.add_apply,Pi.smul_apply,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,hX i,one_pow] at hh
  nlinarith only [hh]

lemma Qenergy_identity {n : ℕ} {f : ℝ → ℝ} {X v : Points n} (r : ℝ)
    (hX : UnitPoints X) (hY : UnitPoints (X+r•v)) (hF : Stationary f X) :
    2*(Energy (dot f) (X+r•v)-Energy (dot f) X) = r^2 * Qenergy f X (r,v) := by
  let u : Points n := fun i => (r • v) i + (r^2/2*‖v i‖^2) • X i
  have hu : Tangent X u := by
    intro i
    dsimp [u]
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hX i]
    nlinarith only [radial_unit r hX hY i]
  have hz := hF u hu
  have haux :
      2*(Energy (dot f) (X+r•v)-Energy (dot f) X) =
        r^2 * Qenergy f X (r,v) + 2*firstVar f X u := by
    simp only [Energy,dot,Qenergy,firstVar,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ht : ⟪(X+r•v) i,(X+r•v) j⟫ =
        ⟪X i,X j⟫+r*edgeSloped X v r i j := by
      simp only [Pi.add_apply,Pi.smul_apply,inner_add_left,inner_add_right,
        real_inner_smul_left,real_inner_smul_right,edgeSloped,edgeD]
      ring
    rw [ht,rem2_eq f ⟪X i,X j⟫]
    simp only [edgeSloped,edgeD,u,Pi.smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  simpa [hz] using haux


end Sphere.Work.M560
