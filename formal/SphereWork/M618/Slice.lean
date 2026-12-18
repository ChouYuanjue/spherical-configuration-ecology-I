import SphereWork.M618.Align
import Mathlib.Tactic.Module

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Real
open scoped Topology RealInnerProductSpace

def torque (v x : E) := v 2 * x 1 - v 1 * x 2
def moment (u : Points 7) := ∑ i, torque (u i) (bipyramid i)
def yAxis := xyz 0 1 0
def zAxis := xyz 0 0 1

lemma torque_pair {A : E →ₗ[ℝ] E} (ha : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0) (v x : E) :
    ⟪v,A x⟫ + ⟪H v,A (H x)⟫ = 2 * ⟪zAxis,A yAxis⟫ * torque v x := by
  have expand (u : E) : u = u 0 • pole + u 1 • yAxis + u 2 • zAxis := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [pole,yAxis,zAxis,xyz]
  have hh (u : E) : H u = u 0 • pole + (-u 1) • yAxis + (-u 2) • zAxis := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [H_apply,pole,yAxis,zAxis,xyz]
  have hd (u : E) : ⟪u,A u⟫ = 0 := by
    have h := ha u u
    rw [real_inner_comm u (A u)] at h
    exact add_self_eq_zero.mp h
  have h01 : ⟪yAxis,A zAxis⟫ = -⟪zAxis,A yAxis⟫ := by
    rw [real_inner_comm]
    exact eq_neg_of_add_eq_zero_left (ha _ _)
  rw [hh v,hh x]
  conv_lhs =>
    lhs
    rw [expand v,expand x]
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hd,h01,torque]
  ring

def flipPerm : Equiv.Perm (Fin 7) := ⟨flip7,flip7,by intro i; fin_cases i <;> rfl,
  by intro i; fin_cases i <;> rfl⟩

lemma in_slice {u : Points 7} (hu : Tangent bipyramid u) (ha : Aligned u)
    (hm : moment u = 0) : inPentSlice u := by
  refine ⟨hu,?_⟩
  rintro w ⟨A,hA,rfl'⟩
  have hs := Equiv.sum_comp flipPerm (fun i => ⟪u i,w i⟫)
  have e (i : Fin 7) : ⟪u i,w i⟫ + ⟪u (flipPerm i),w (flipPerm i)⟫ =
      2 * ⟪zAxis,A yAxis⟫ * torque (u i) (bipyramid i) := by
    simp only [rfl',show (flipPerm : Fin 7 → Fin 7) = flip7 from rfl,
      ← ha i,← b_aligned i,torque_pair hA]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => e i
  unfold moment at hm
  rw [Finset.sum_add_distrib,hs,← Finset.mul_sum,hm,mul_zero] at he
  exact add_self_eq_zero.mp he

def C := criticalMode (1,0)
def D := criticalMode (0,1)

lemma decompose_mode (z : Param) : criticalMode z = z.1 • C + z.2 • D := by
  funext i; unfold C D criticalMode
  simp only [Pi.add_apply,Pi.smul_apply]
  by_cases h : i.val < 2
  · simp only [h,↓reduceIte,smul_zero,add_zero]
  · simp only [h,↓reduceIte]
    apply PiLp.ext; intro j; fin_cases j <;> simp [xyz]

lemma mode_sym :
    (∀ i, H (C i) = -C (flip7 i)) ∧ Aligned D := by
  have pair (i j : ℕ) (he : i+j = 5) :
      H (C (pentRingIndex i)) = -C (pentRingIndex j) ∧
      H (D (pentRingIndex i)) = D (pentRingIndex j) := by
    have ht : 2*θ j = 2*π - 2*θ i + 2*π := by
      have hn : (i:ℝ)+j = 5 := by exact_mod_cast he
      unfold θ step
      linear_combination (4*π/5)*hn
    simp only [C,D,modePoint,ht,cos_add_two_pi,sin_add_two_pi,cos_two_pi_sub,sin_two_pi_sub]
    constructor <;> apply PiLp.ext <;> intro k <;> fin_cases k <;> simp [H_apply,xyz]
  suffices ∀ i, H (C i) = -C (flip7 i) ∧ H (D i) = D (flip7 i) from
    ⟨fun i => (this i).1,fun i => (this i).2⟩
  intro i
  fin_cases i
  · simp [C,D,criticalMode,flip7]
  · simp [C,D,criticalMode,flip7]
  · exact pair 0 5 rfl
  · exact pair 1 4 rfl
  · exact pair 2 3 rfl
  · exact pair 3 2 rfl
  · exact pair 4 1 rfl

lemma moment_D : moment D = 0 := by
  let t := fun i => torque (D i) (bipyramid i)
  have he (i : Fin 7) : t (flip7 i) = t i := by
    unfold t; rw [← mode_sym.2 i,← b_aligned i]; simp [torque,H_apply,xyz]
  have ht (j) : t (pentRingIndex j) = sin (2*θ j)*sin (θ j) := by
    simp [t,D,modePoint,ringPoint,torque,xyz]
  have h0 : t 0 = 0 := by simp [t,D,criticalMode,torque]
  have h2 : t 2 = 0 := by simpa [θ,pentRingIndex] using ht 0
  have h34 : t 3 + t 4 = 0 := by
    change t (pentRingIndex 1) + t (pentRingIndex 2) = _
    rw [ht,ht,show θ 2 = 2*θ 1 by simp [θ],show 2*(2*θ 1) = 2*π-θ 1 by simp [θ,step]; ring,
      sin_two_pi_sub]
    ring
  have h1 : t 1 = t 0 := he 0
  have h5 : t 5 = t 4 := he 4
  have h6 : t 6 = t 3 := he 3
  change ∑ i, t i = 0
  simp only [Fin.sum_univ_succ]
  change t 0 + (t 1 + (t 2 + (t 3 + (t 4 + (t 5 + (t 6 + 0)))))) = 0
  linarith

def pairing (u v : Points 7) := ∑ i, ⟪u i,v i⟫

lemma D_pos : 0 < pairing D D := by
  have a : 0 < 2*θ 1 := by unfold θ step; positivity
  have b : 2*θ 1 < π := by norm_num [θ,step]; linarith [pi_pos]
  have h : D (pentRingIndex 1) ≠ 0 := by
    intro he
    have hz := congrArg (fun x : E => x 2) he
    simp [D,modePoint,xyz] at hz
    exact (sin_pos_of_pos_of_lt_pi a b).ne hz.symm
  exact Finset.sum_pos' (fun _ _ => real_inner_self_nonneg)
    ⟨_,Finset.mem_univ _,real_inner_self_pos.mpr h⟩

def coeff (u : Points 7) := pairing u D / pairing D D
def rest (u : Points 7) := u - coeff u • D

lemma rest_stable {u : Points 7} (hu : Tangent bipyramid u) (ha : Aligned u)
    (hm : moment u = 0) : inStableBlock (rest u) := by
  have hs := in_slice hu ha hm
  have hd := in_slice (mode_tangent (0,1)) mode_sym.2 moment_D
  have hr : inPentSlice (rest u) := by
    refine ⟨fun i => ?_,fun v hv => ?_⟩
    · simp [rest,inner_sub_right,real_inner_smul_right,hu i,show ⟪bipyramid i,D i⟫ = 0 from hd.1 i]
    · have e : ∑ i, ⟪D i,v i⟫ = 0 := hd.2 v hv
      simp [rest,inner_sub_left,real_inner_smul_left,Finset.sum_sub_distrib,
        ← Finset.mul_sum,hs.2 v hv,e]
  have har : Aligned (rest u) := by
    intro i; simp [rest,ha i,mode_sym.2 i]
  have hC : pairing (rest u) C = 0 := by
    have e (i) : ⟪rest u (flipPerm i),C (flipPerm i)⟫ = -⟪rest u i,C i⟫ := by
      rw [← inner_neg_right,← H.inner_map_map (rest u i) (-(C i)),map_neg,har i,
        mode_sym.1 i,neg_neg]
      rfl
    have he := Equiv.sum_comp flipPerm (fun i => ⟪rest u i,C i⟫)
    simp only [e,Finset.sum_neg_distrib] at he
    unfold pairing; linarith
  have hD : pairing (rest u) D = 0 := by
    have e := div_mul_cancel₀ (pairing u D) D_pos.ne'
    unfold pairing at *
    simp only [rest,coeff,pairing,Pi.sub_apply,Pi.smul_apply,inner_sub_left,real_inner_smul_left,
      Finset.sum_sub_distrib,← Finset.mul_sum,e,sub_self]
  refine ⟨hr,fun z => ?_⟩
  unfold pairing at hC hD
  simp [decompose_mode z,inner_add_right,real_inner_smul_right,Finset.sum_add_distrib,
    ← Finset.mul_sum,hC,hD]

end Sphere.Proofs.M618Work
