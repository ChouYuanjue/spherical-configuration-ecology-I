import SphereTasks.Part4
import SphereWork.M440.Angles
import SphereWork.M440.Sums
import Mathlib.Tactic.Module

noncomputable section
namespace Sphere.Proofs.M440Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private def north : E := xyz 0 0 1

private lemma coord_inner (x y : E) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero, RCLike.inner_apply, conj_trivial]
  change y 0*x 0 + (y 1*x 1 + y 2*x 2) = _
  ring

private lemma inner_north (x : E) : ⟪x,north⟫ = x 2 := by
  rw [coord_inner]
  change x 0 * (0:ℝ) + x 1 * 0 + x 2 * 1 = x 2
  ring

private lemma norm_north : ‖north‖ = 1 := by
  have hs : ‖north‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_north]; rfl
  nlinarith [norm_nonneg north]

private lemma align_axis (u : E) (hu : ‖u‖ = 1) :
    ∃ H : E → E,
      (∀ x y, ⟪H x,H y⟫ = ⟪x,y⟫) ∧ H u = north ∧
      (∀ (x y : E) (t : ℝ), H (x - t • y) = H x - t • H y) := by
  by_cases h : u = north
  · exact ⟨id,fun _ _ => rfl,h,fun _ _ _ => rfl⟩
  let v := u - north
  let β := 2 / ⟪v,v⟫
  let H (x : E) := x - (β * ⟪x,v⟫) • v
  have hv : v ≠ 0 := sub_ne_zero.mpr h
  have hvn : ⟪v,v⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  have hb : β * ⟪v,v⟫ = 2 := div_mul_cancel₀ _ hvn
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x y
    simp only [H, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm y v]
    calc
      _ = ⟪x,y⟫ + β * ⟪x,v⟫ * ⟪y,v⟫ * (β * ⟪v,v⟫ - 2) := by ring
      _ = _ := by rw [hb]; ring
  · have hu' : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
    have hn' : ⟪north,north⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq,norm_north]; norm_num
    have he : ⟪v,v⟫ = 2*⟪u,v⟫ := by
      dsimp [v]
      simp only [inner_sub_left,inner_sub_right,hu',hn']
      rw [real_inner_comm north u]
      ring
    have h1 : β * ⟪u,v⟫ = 1 := by rw [he, mul_comm (2 : ℝ), ← mul_assoc] at hb; linarith
    rw [show H u = u - (β * ⟪u,v⟫) • v by rfl, h1, one_smul]
    exact sub_sub_cancel _ _
  · intro x y t
    simp only [H, inner_sub_left, real_inner_smul_left, mul_sub, sub_smul, mul_left_comm]
    module

private def horizontal (x : E) : ℂ := ⟨x 0,x 1⟩
def sign (b : Bool) : ℝ := if b then -1 else 1

private lemma horizontal_norm {x : E} {z : ℝ} (hx : ‖x‖^2 = 1) (hz : x 2 = z) :
    ‖horizontal x‖ = Real.sqrt (1-z^2) := by
  have hs : ‖horizontal x‖^2 = 1-z^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [← real_inner_self_eq_norm_sq, coord_inner, hz] at hx
    change x 0*x 0 + x 1*x 1 = _
    nlinarith
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

lemma mirror_data (X : Points 8) (u : E) (hu : ‖u‖ = 1) (hX : Configuration X)
    (l : Fin 4 × Bool ≃ Fin 8)
    (hp : ∀ i, 0 < ⟪X (l (i,false)),u⟫)
    (hr : ∀ i, X (l (i,true)) = reflection u (X (l (i,false)))) :
    ∃ L : Fin 4 × Bool ≃ Fin 8, ∃ q g : Fin 4 → ℝ,
      (∀ i, q i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, 0 ≤ g i) ∧ (∑ i, g i) = 2 ∧
      (∀ i, ⟪X (L (i,false)), X (L (i,true))⟫ = 1-2*q i) ∧
      ∀ i b c, let j := finRotate 4 i
        ⟪X (L (i,b)), X (L (j,c))⟫ =
          gapBase (q i) (q j) (g i) + sign b * sign c * Real.sqrt (q i*q j) := by
  classical
  obtain ⟨H,hH,hHu,hsub⟩ := align_axis u hu
  let base (i : Fin 4) := H (X (l (i,false)))
  let z (i : Fin 4) := ⟪X (l (i,false)),u⟫
  let a (i : Fin 4) := horizontal (base i)
  have hz (i : Fin 4) : base i 2 = z i := by
    rw [← inner_north, ← hHu, hH]
  have hb (i : Fin 4) : ‖base i‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hH, real_inner_self_eq_norm_sq, hX.2]
    norm_num
  have ha (i : Fin 4) : ‖a i‖ = Real.sqrt (1-(z i)^2) :=
    horizontal_norm (hb i) (hz i)
  have hq (i : Fin 4) : (z i)^2 ∈ Set.Icc (0:ℝ) 1 := by
    have hz1 : z i ≤ 1 := (unit_inner_bounds (hX.2 (l (i,false))) hu).2
    exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ (hp i).le hz1 2⟩
  have hs (i : Fin 4) (b : Bool) :
      H (X (l (i,b))) = base i - (if b then 2*z i else 0) • north := by
    cases b
    · simp [base]
    · simp [hr, reflection, hsub, hHu, z, base]
  have hcoord (i : Fin 4) (b : Bool) :
      H (X (l (i,b))) 0 = (a i).re ∧ H (X (l (i,b))) 1 = (a i).im ∧
        H (X (l (i,b))) 2 = sign b * z i := by
    rw [hs]
    constructor
    · change base i 0 - (if b then 2*z i else 0)*0 = base i 0
      ring
    constructor
    · change base i 1 - (if b then 2*z i else 0)*0 = base i 1
      ring
    · change base i 2 - (if b then 2*z i else 0)*1 = sign b*z i
      rw [hz i]
      cases b <;> simp [sign] <;> ring
  obtain ⟨σ,g,hg,hg2,hcos⟩ :=
    cyclic_gaps (n := 3) (fun i => (a i).arg)
      (fun i => (Complex.neg_pi_lt_arg _).le) (fun i => Complex.arg_le_pi _)
  let L := (Equiv.prodCongr σ (Equiv.refl Bool)).trans l
  let q (i : Fin 4) := (z (σ i))^2
  refine ⟨L,q,g,fun i => hq (σ i),hg,hg2,?_,?_⟩
  · intro i
    change ⟪X (l (σ i,false)),X (l (σ i,true))⟫ = 1-2*q i
    rw [hr,reflection,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hX.2]
    dsimp [q,z]
    ring
  · intro i b c
    let j := finRotate 4 i
    change ⟪X (l (σ i,b)),X (l (σ j,c))⟫ =
      gapBase (q i) (q j) (g i) + sign b * sign c * Real.sqrt (q i*q j)
    rw [← hH,coord_inner]
    obtain ⟨h0,h1,h2⟩ := hcoord (σ i) b
    obtain ⟨h0',h1',h2'⟩ := hcoord (σ j) c
    rw [h0,h1,h2,h0',h1',h2',complex_dot,ha,ha, gapBase]
    have hsqrt (k : Fin 4) : Real.sqrt (q k) = z (σ k) :=
      Real.sqrt_sq (hp (σ k)).le
    rw [Real.sqrt_mul (sub_nonneg.mpr (hq (σ i)).2), Real.sqrt_mul (hq (σ i)).1, hsqrt,hsqrt]
    rw [hcos i]
    ring

end Sphere.Proofs.M440Work
