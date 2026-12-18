import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Set Metric Module
open scoped Topology
namespace Sphere.Proofs.M504Work

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

def forgetStrongDual : (N →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ N where
  toFun b := b.toLinearMap
  invFun b := b.toContinuousLinearMap
  left_inv b := by ext x; rfl
  right_inv b := by ext x; rfl
  map_add' a b := rfl
  map_smul' c a := rfl

theorem positive_form_invertible {H : N →L[ℝ] (N →L[ℝ] ℝ)}
    (h : ∀ v : N, v ≠ 0 → 0 < H v v) : H.IsInvertible := by
  let e : (N →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ N := forgetStrongDual
  letI : FiniteDimensional ℝ (N →L[ℝ] ℝ) := FiniteDimensional.of_injective
    e.toLinearMap e.injective
  have hdim : finrank ℝ N = finrank ℝ (N →L[ℝ] ℝ) := calc
    _ = finrank ℝ (Module.Dual ℝ N) := (Subspace.dual_finrank_eq (K:=ℝ) (V:=N)).symm
    _ = _ := e.finrank_eq.symm
  have hi : Function.Injective H := by
    intro v w he
    by_contra hn
    have hz : H (v-w) = 0 := by rw [map_sub,he,sub_self]
    have hp := h (v-w) (sub_ne_zero.mpr hn)
    rw [hz,ContinuousLinearMap.zero_apply] at hp
    exact (lt_irrefl 0) hp
  have hs : Function.Surjective H :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f:=H.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem positive_form_eventually {H : N →L[ℝ] (N →L[ℝ] ℝ)}
    (h : ∀ v : N, v ≠ 0 → 0 < H v v) :
    ∀ᶠ B in 𝓝 H, ∀ v : N, v ≠ 0 → 0 < B v v := by
  have hc : Continuous (fun v : N => H v v) := H.continuous.clm_apply continuous_id
  obtain ⟨c,hc0,hcS⟩ := (isCompact_sphere (0:N) 1).exists_forall_le' hc.continuousOn
    (a:=0) (fun v hv => h v (fun hz => by
      subst v
      exact (by simpa [mem_sphere] using hv : False)))
  have hball : Metric.ball H c ∈ 𝓝 H := Metric.ball_mem_nhds H hc0
  filter_upwards [hball] with B hB
  intro v hv
  let u : N := ‖v‖⁻¹ • v
  have hv0 := norm_pos_iff.mpr hv
  have hu : ‖u‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hv0.le),
      inv_mul_cancel₀ hv0.ne']
  have hgap : c ≤ H u u := hcS u (by simpa only [mem_sphere,dist_zero_right] using hu)
  have hdist : |B u u-H u u| < c := by
    have hBdist : dist B H < c := hB
    have hB' : ‖B-H‖ < c := lt_of_eq_of_lt (dist_eq_norm B H).symm hBdist
    have hl : ‖(B-H) u u‖ ≤ ‖B-H‖ := calc
      _ ≤ ‖(B-H) u‖ * ‖u‖ := ((B-H) u).le_opNorm u
      _ ≤ ‖B-H‖ * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right ((B-H).le_opNorm u) (norm_nonneg _)
      _ = _ := by rw [hu,mul_one,mul_one]
    simpa only [ContinuousLinearMap.sub_apply,Real.norm_eq_abs] using hl.trans_lt hB'
  have hb : 0 < B u u := by linarith [(abs_lt.mp hdist).1]
  have heq : B u u = (‖v‖⁻¹)^2 * B v v := by
    change B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,pow_two,mul_assoc]
  by_contra hbad
  have hneg : (‖v‖⁻¹)^2 * B v v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt hbad)
  exact hb.not_ge (heq.trans_le hneg)

end Sphere.Proofs.M504Work
