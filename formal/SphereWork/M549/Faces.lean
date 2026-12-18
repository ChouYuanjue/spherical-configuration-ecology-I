import SphereWork.M549.Scaling

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-- Index the four pairs of adjacent edges by their first label modulo four. -/
def face (i : Fin 4) := ![Cab,Chb,Che,Cae] i
def factor (δ : ℝ) := (1+eightK)*δ
def scaledFace (i : Fin 4) (δ : ℝ) (z : Coord) :=
  dslope (fun t => face i (params t z) - cap t) 0 δ / (1+eightK)

def nearBase (p : P4) := Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)
lemma params_good (z : Coord) : ∀ᶠ p in 𝓝 ((0:ℝ),z), nearBase (params p.1 p.2) :=
  (params_tendsto z).eventually good_near

lemma factor_pos {δ : ℝ} (h : 0 < δ) : 0 < factor δ :=
  mul_pos (add_pos one_pos K_pos) h

lemma face_base (i : Fin 4) : face i base = codeQ := by
  obtain ⟨a,b,c,d⟩ := C_cen q_pos.le q_lt_one.le
  fin_cases i <;> simp [face,base,a,b,c,d]

lemma face_exact (i : Fin 4) (δ : ℝ) (z : Coord) :
    face i (params δ z) - cap δ = factor δ * scaledFace i δ z := by
  have e := slope_identity (fun t => face i (params t z) - cap t) δ
  simp only [params_zero,cap_zero,face_base,sub_self,sub_zero] at e
  rw [← e,factor,scaledFace]
  have k := K_pos
  field_simp

abbrev startEdge (i : Fin 4) : Fin 8 := i.castLE (by decide)
abbrev endEdge (i : Fin 4) : Fin 8 := i.succ.castLE (by decide)

lemma face_inner (i : Fin 4) {δ : ℝ} {z : Coord} (hp : nearBase (params δ z)) :
    face i (params δ z) = ⟪shapeAt δ z (startEdge i), shapeAt δ z (endEdge i)⟫ := by
  let p := params δ z
  have e : shapeAt δ z = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := inHalf_hgt p
  rw [e,hp.ip]
  fin_cases i <;> rfl

private lemma qpos_smooth {a b c : P4 → ℝ} (ca : ContDiffAt ℝ ∞ a base)
    (cb : ContDiffAt ℝ ∞ b base) (cc : ContDiffAt ℝ ∞ c base)
    (ha : a base = Real.sqrt codeQ) (hb : b base = Real.sqrt codeQ) :
    ContDiffAt ℝ ∞ (fun p => Qp (a p) (b p) (c p)) base := by
  have ra : ContDiffAt ℝ ∞ (fun p => R (a p)) base :=
    (contDiffAt_const.sub (ca.pow 2)).sqrt (by rw [ha,sq_sqrt_q]; exact (sub_pos.mpr q_lt_one).ne')
  have rb : ContDiffAt ℝ ∞ (fun p => R (b p)) base :=
    (contDiffAt_const.sub (cb.pow 2)).sqrt (by rw [hb,sq_sqrt_q]; exact (sub_pos.mpr q_lt_one).ne')
  exact (ca.mul cb).neg.add ((ra.mul rb).mul cc)

lemma edge_smooth (i : Fin 4) : ContDiffAt ℝ ∞ (face i) base := by
  have sm : ContDiffAt ℝ ∞ (fun p : P4 => Real.sqrt p.1) base :=
    contDiffAt_fst.sqrt q_pos.ne'
  have a : ContDiffAt ℝ ∞ hA base := by unfold hA; fun_prop
  have b : ContDiffAt ℝ ∞ hB base := by unfold hB; fun_prop
  have u : ContDiffAt ℝ ∞ hH base := by unfold hH; fun_prop
  have v : ContDiffAt ℝ ∞ hE base := by unfold hE; fun_prop
  have c : ContDiffAt ℝ ∞ hC base := by unfold hC; fun_prop
  have s : ContDiffAt ℝ ∞ hS base := by unfold hS; fun_prop
  obtain ⟨aa,bb,hh,ee,-⟩ := base_vals
  fin_cases i
  · exact qpos_smooth a b c aa bb
  · exact qpos_smooth u b s hh bb
  · exact qpos_smooth u v c hh ee
  · exact qpos_smooth a v s aa ee

lemma face_smooth (i : Fin 4) (z : Coord) :
    ContDiffAt ℝ ∞ (Function.uncurry (scaledFace i)) (0,z) := by
  let f := fun z : Coord => fun t => face i (params t z) - cap t
  have c := edge_smooth i
  rw [← params_zero z] at c
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (z,0) :=
    (c.comp (f := fun p : Coord × ℝ => params p.2 p.1) (z,0)
      (params_smooth.contDiffAt.comp (z,0) (contDiffAt_snd.prodMk contDiffAt_fst))).sub
      (show ContDiffAt ℝ ∞ (fun p : Coord × ℝ => cap p.2) (z,0) by unfold cap; fun_prop)
  exact ((slope_smooth h).comp (f := Prod.swap) (0,z)
    (contDiffAt_snd.prodMk contDiffAt_fst)).div_const _

namespace EdgeJet

private def raw (a δ : ℝ) := Real.sqrt (cap δ) * Real.exp (radius δ * a)
private def dheight (a : ℝ) := 1/(2*zq) + zq*eightL*a

private lemma initial (a : ℝ) : raw a 0 = zq := by simp [raw,zq]

private lemma dcap : HasDerivAt cap 1 0 := (hasDerivAt_id' (0:ℝ)).const_add codeQ

private lemma drad : HasDerivAt radius eightL 0 := by
  exact ((hasDerivAt_id' (0:ℝ)).const_mul eightL).congr_deriv (mul_one _)

private lemma raw_deriv (a : ℝ) : HasDerivAt (raw a) (dheight a) 0 := by
  refine ((dcap.sqrt (by rw [cap_zero]; exact q_pos.ne')).fun_mul
    (drad.mul_const a).exp).congr_deriv ?_
  simp [dheight,zq]
  ring

private lemma prod_height (a : ℝ) : zq * dheight a = 1/2 + codeQ*eightL*a := by
  have nz : zq ≠ 0 := sqrt_q_pos.ne'
  have q : zq^2 = codeQ := sq_sqrt_q
  unfold dheight
  rw [mul_add,show zq*(1/(2*zq)) = 1/2 by field_simp,← q]
  ring

private lemma raw_R_deriv (a : ℝ) : HasDerivAt (fun t => R (raw a t))
    (-(zq * dheight a)/R zq) 0 := by
  have q : zq^2 = codeQ := sq_sqrt_q
  have ha := (raw_deriv a).fun_pow 2
  refine ((ha.const_sub 1).sqrt ?_).congr_deriv ?_
  · rw [initial,q]; exact (sub_pos.mpr q_lt_one).ne'
  · rw [initial,R]
    norm_num
    ring

lemma constant : codeQ*eightK*eightL = 1+eightK := by
  have a := K_pos
  have b := q_pos
  unfold eightL
  field_simp

private lemma deriv_near (a b : ℝ) {g : ℝ → ℝ} (g0 : g 0 = Real.sqrt 2/2)
    (dg : HasDerivAt g 0 0) :
    deriv (fun t => Qp (raw a t) (raw b t) (g t) - cap t) 0 =
      (1+eightK)*(-1-(a+b)) := by
  have nr : R zq ≠ 0 := (R_pos (by rw [show zq^2 = codeQ from sq_sqrt_q]; exact q_lt_one)).ne'
  have e := ((raw_deriv a).fun_mul (raw_deriv b)).neg.add
    (((raw_R_deriv a).fun_mul (raw_R_deriv b)).fun_mul dg)
  have h := (e.sub dcap).deriv
  change deriv (fun t => Qp (raw a t) (raw b t) (g t) - cap t) 0 = _ at h
  rw [h,initial,initial,g0]
  have k : Real.sqrt 2/2 = eightK - 1 := by
    unfold eightK
    have := sqrt2_sq
    field_simp
    linarith
  rw [k,mul_comm (dheight a) zq]
  have hh (x : ℝ) : -(zq*dheight x) / R zq * R zq = -(zq*dheight x) := div_mul_cancel₀ _ nr
  rw [mul_comm (R zq) (-(zq*dheight b)/R zq),hh,hh,prod_height,prod_height]
  linear_combination -(a+b)*constant

private lemma angle (w : ℝ) :
    HasDerivAt (fun t => Real.pi/4 + radius t ^ 2 * w) 0 0 := by
  refine (((drad.fun_pow 2).mul_const w).const_add _).congr_deriv ?_
  simp

private lemma co (w : ℝ) : HasDerivAt (fun t => Real.cos (Real.pi/4 + radius t ^ 2 * w)) 0 0 :=
  (angle w).cos.congr_deriv (by simp)
private lemma si (w : ℝ) : HasDerivAt (fun t => Real.sin (Real.pi/4 + radius t ^ 2 * w)) 0 0 :=
  (angle w).sin.congr_deriv (by simp)

lemma at_zero (i : Fin 4) (z : Coord) : scaledFace i 0 z =
    ![-z.1-1,z.2.1-1,z.1-1,-z.2.1-1] i := by
  rw [scaledFace,dslope_same,div_eq_iff (add_pos one_pos K_pos).ne']
  have a := deriv_near (uh z) (vh z) (by simp) (co z.2.2)
  have b := deriv_near (-uh z) (vh z) (by simp) (si z.2.2)
  have c := deriv_near (-uh z) (-vh z) (by simp) (co z.2.2)
  have d := deriv_near (uh z) (-vh z) (by simp) (si z.2.2)
  simp only [raw,mul_neg] at a b c d
  fin_cases i <;> simp [face,Cab,Chb,Che,Cae,hA,hB,hH,hE,hC,hS,params,stretch] <;>
    first | rw [a] | rw [b] | rw [c] | rw [d]
  all_goals unfold uh vh; ring

end EdgeJet

end Sphere.Proofs.M549Work
