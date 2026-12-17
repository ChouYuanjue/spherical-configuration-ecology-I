import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped RealInnerProductSpace ComplexConjugate

namespace Sphere.Proofs
open Sphere.Tasks

namespace M319Aux

abbrev J := Fin 5
abbrev Mat := J → J → ℝ
abbrev Vec5 := J → ℝ

lemma remove_poles {X : Points 7} (hop : hasOpposite X) :
    ∃ u : E, ∃ Y : Points 5, (∃ i,X i = u) ∧ (∀ k,∃ j,X j = Y k) ∧
      ∀ F : E → ℝ, ∑ k,F (X k) = F u + (F (-u) + ∑ k,F (Y k)) := by
  obtain ⟨i,j,hij,h⟩ := hop
  let τ := Equiv.swap (0 : Fin 7) i
  have hi : τ 0 = i := Equiv.swap_apply_left _ _
  have hn : 0 ≠ τ.symm j := fun e => hij (by rw [← hi,e,τ.apply_symm_apply])
  let σ := (Equiv.swap (1 : Fin 7) (τ.symm j)).trans τ
  have hs : σ 0 = i := by simp [σ,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 7) ≠ 1) hn,hi]
  have ht : σ 1 = j := by simp [σ]
  refine ⟨X i,fun k => X (σ k.succ.succ),⟨i,rfl⟩,fun _ => ⟨_,rfl⟩,fun F => ?_⟩
  rw [← Equiv.sum_comp σ (fun k => F (X k)),Fin.sum_univ_succ,Fin.sum_univ_succ,hs]
  change F (X i) + (F (X (σ 1)) + _) = _
  rw [ht,show X j = -X i by rw [h,neg_neg]]

lemma first {X : Points 7} (hx : design7 X) (x : E) : ∑ k,⟪x,X k⟫ = 0 := by
  rw [← inner_sum,hx.2.1,inner_zero_right]

lemma second {X : Points 7} (hx : design7 X) (x y : E) :
    ∑ k,⟪x,X k⟫ * ⟪y,X k⟫ = 7/3 * ⟪x,y⟫ := by
  calc
    _ = ∑ k,∑ i,∑ j,(x i * y j) * (X k i * X k j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PiLp.inner_apply,PiLp.inner_apply,Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      simp
      ring
    _ = ∑ i,∑ j,(x i * y j) * (∑ k,X k i * X k j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp [hx.2.2,PiLp.inner_apply,mul_ite,Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring

structure Moments (g : Mat) (z : Vec5) : Prop where
  symm : ∀ i j,g i j = g j i
  diag : ∀ i,g i i = 1
  cg : ∀ i,∑ j,g i j = 0
  cz : ∑ j,z j = 0
  zz : ∑ j,z j * z j = 1/3
  gz : ∀ i,∑ j,g i j * z j = z i / 3
  gg : ∀ i j,∑ k,g i k * g j k = 7/3 * g i j - 2*z i*z j

lemma moments {X : Points 7} (hx : design7 X) {u : E} {Y : Points 5}
    (hu : ‖u‖ = 1) (hy : UnitPoints Y)
    (hr : ∀ F : E → ℝ, ∑ k,F (X k) = F u + (F (-u) + ∑ k,F (Y k))) :
    Moments (dGram Y) (fun i => ⟪Y i,u⟫) := by
  have h1 (x : E) : ∑ k,⟪x,Y k⟫ = 0 := by
    have h := first hx x
    rw [hr (fun t => ⟪x,t⟫),inner_neg_right] at h
    linarith
  have h2 (x y : E) : ∑ k,⟪x,Y k⟫ * ⟪y,Y k⟫ = 7/3 * ⟪x,y⟫ - 2*⟪x,u⟫*⟪y,u⟫ := by
    have h := second hx x y
    rw [hr (fun t => ⟪x,t⟫ * ⟪y,t⟫),inner_neg_right,inner_neg_right] at h
    linarith
  refine ⟨fun _ _ => real_inner_comm _ _,fun i => ?_,fun i => h1 _,?_,?_,fun i => ?_,fun i j => h2 _ _⟩
  · rw [dGram,real_inner_self_eq_norm_sq,hy i,one_pow]
  · simpa only [real_inner_comm u] using h1 u
  · have h := h2 u u
    rw [real_inner_self_eq_norm_sq,hu] at h
    simpa only [real_inner_comm u] using h.trans (by norm_num : _ = (1:ℝ)/3)
  · have h := h2 (Y i) u
    rw [real_inner_self_eq_norm_sq,hu] at h
    simpa only [dGram,real_inner_comm u] using h.trans (by ring : _ = ⟪Y i,u⟫/3)

-- Seven times the last one-dimensional projection. The subtraction
-- of 18 zzᵀ accounts for the short eigenvalue of the five-point Gram.
def R (g : Mat) (z : Vec5) : Mat := fun i j =>
  (if i = j then 7 else 0) - 7/5 - 3*g i j - 18*z i*z j

lemma action (g : Mat) (z : Vec5) (i : J) (x : Vec5) :
    ∑ j,R g z i j*x j = 7*x i - 7/5*(∑ j,x j) -
      3*(∑ j,g i j*x j) - 18*z i*(∑ j,z j*x j) := by
  simp only [R,sub_mul,ite_mul,zero_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]

variable {g : Mat} {z : Vec5}

lemma res_center (h : Moments g z) (i : J) : ∑ k,R g z i k = 0 := by
  simpa [h.cg,h.cz,J] using action g z i (fun _ => 1)

lemma res_z (h : Moments g z) (i : J) : ∑ k,R g z i k * z k = 0 := by
  rw [action,h.zz,h.cz,h.gz]
  ring

lemma res_g (h : Moments g z) (i j : J) : ∑ k,R g z i k * g j k = 0 := by
  rw [action,h.cg,h.gg,h.symm j i,show ∑ k,z k * g j k = z j / 3 by
    simpa only [mul_comm] using h.gz j]
  ring

lemma res_sq (h : Moments g z) (i j : J) :
    ∑ k,R g z i k * R g z j k = 7*R g z i j := by
  have hi : ∑ k,g j k*R g z i k = 0 := by simpa only [mul_comm] using res_g h i j
  have hz : ∑ k,z k*R g z i k = 0 := by simpa only [mul_comm] using res_z h i
  simp_rw [mul_comm (R g z i _) (R g z j _)]
  rw [action,res_center h,hi,hz]
  ring

lemma res_trace (h : Moments g z) : ∑ k,R g z k k = 7 := by
  simp only [R,ite_true,h.diag,mul_assoc,Finset.sum_sub_distrib,
    ← Finset.mul_sum,h.zz,Finset.sum_const]
  norm_num [J]

lemma factor (h : Moments g z) :
    ∃ v : Vec5,(∀ i j,R g z i j = v i * v j) ∧
      (∑ i,v i = 0) ∧ (∑ i,v i*z i = 0) ∧ ∑ i,v i*v i = 7 := by
  let r := R g z
  have hp : ∃ k,r k k > 0 := by
    by_contra! hneg
    have : ∑ k,r k k ≤ 0 := Finset.sum_nonpos (fun k _ => hneg k)
    rw [res_trace h] at this
    norm_num at this
  obtain ⟨k,hk⟩ := hp
  have hn (i : J) : 0 ≤ r k k*r i i - (r k i)^2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (r k) (r i)
    simp only [sq,r,res_sq h] at hc
    unfold r
    linarith
  have he (i : J) : r k k*r i i = (r k i)^2 := by
    have hs : ∑ x,(r k k*r x x - (r k x)^2) = 0 := by
      simp only [sq,Finset.sum_sub_distrib,← Finset.mul_sum,r,res_trace h,res_sq h]
      ring
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp
      hs i (Finset.mem_univ _))
  have dep (i j : J) : r k k * r i j = r k i * r k j := by
    let d (a : J) := r k k * r i a - r k i * r k a
    have hs : ∑ a,d a ^ 2 = 0 := by
      have hh (a : J) : d a ^ 2 =
          r k k ^ 2 * (r i a*r i a) - (2*r k k*r k i) * (r k a*r i a) +
          r k i ^ 2 * (r k a*r k a) := by unfold d; ring
      simp only [hh,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,r,res_sq h]
      unfold r at he
      linear_combination 7 * R g z k k * he i
    have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (d a))).mp
      hs j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  let v (i : J) := r k i / Real.sqrt (r k k)
  have hv (i j : J) : r i j = v i * v j := by
    rw [show v i * v j = r k i * r k j / (Real.sqrt (r k k))^2 by
      unfold v;rw [div_mul_div_comm, sq],Real.sq_sqrt hk.le,eq_div_iff hk.ne',mul_comm]
    exact dep _ _
  refine ⟨v,hv,?_,?_,?_⟩
  · unfold v
    rw [← Finset.sum_div,res_center h,zero_div]
  · unfold v
    simp only [div_mul_eq_mul_div,← Finset.sum_div,r,res_z h,zero_div]
  · simp only [← hv]
    exact res_trace h

def pairs (w : J → ℂ) := w 0 * w 1 +
    w 0 * w 2 +
    w 0 * w 3 +
    w 0 * w 4 +
    w 1 * w 2 +
    w 1 * w 3 +
    w 1 * w 4 +
    w 2 * w 3 +
    w 2 * w 4 +
    w 3 * w 4
def triples (w : J → ℂ) := w 2*w 3*w 4 +
    w 1*w 3*w 4 +
    w 1*w 2*w 4 +
    w 1*w 2*w 3 +
    w 0*w 3*w 4 +
    w 0*w 2*w 4 +
    w 0*w 2*w 3 +
    w 0*w 1*w 4 +
    w 0*w 1*w 3 +
    w 0*w 1*w 2
def prod5 (w : J → ℂ) := w 0*w 1*w 2*w 3*w 4

lemma reciprocal (w : J → ℂ) (hu : ∀ i,w i * conj (w i) = 1) :
    prod5 w * conj (pairs w) = triples w := by
  have comp (i j : J) (a : ℂ) (h : prod5 w = a * (w i * w j)) :
      prod5 w * conj (w i * w j) = a := by
    rw [h,mul_assoc,map_mul,mul_mul_mul_comm (w i),hu,hu,one_mul,mul_one]
  simp only [pairs,triples,map_add,mul_add]
  rw [comp 0 1 (w 2*w 3*w 4) (by unfold prod5; ring)]
  rw [comp 0 2 (w 1*w 3*w 4) (by unfold prod5; ring)]
  rw [comp 0 3 (w 1*w 2*w 4) (by unfold prod5; ring)]
  rw [comp 0 4 (w 1*w 2*w 3) (by unfold prod5; ring)]
  rw [comp 1 2 (w 0*w 3*w 4) (by unfold prod5; ring)]
  rw [comp 1 3 (w 0*w 2*w 4) (by unfold prod5; ring)]
  rw [comp 1 4 (w 0*w 2*w 3) (by unfold prod5; ring)]
  rw [comp 2 3 (w 0*w 1*w 4) (by unfold prod5; ring)]
  rw [comp 2 4 (w 0*w 1*w 3) (by unfold prod5; ring)]
  rw [comp 3 4 (w 0*w 1*w 2) (by unfold prod5; ring)]

lemma newton (w : J → ℂ) (h1 : ∑ i,w i = 0) (h2 : ∑ i,w i ^ 2 = 5/13) :
    pairs w = -5/26 ∧ ∑ i,w i ^ 3 = 3 * triples w := by
  have hn : (∑ i,w i)^2 = (∑ i,w i^2) + 2*pairs w := by
    simp [J,Fin.sum_univ_succ,pairs]
    ring
  have hm : ∑ i,w i^3 = (∑ i,w i)^3 - 3*(∑ i,w i)*pairs w + 3*triples w := by
    simp [J,Fin.sum_univ_succ,pairs,triples]
    ring
  rw [h1,h2] at hn
  rw [h1] at hm
  constructor
  · linear_combination - hn / 2
  · simpa using hm

lemma cube_sum (w : J → ℂ) (hu : ∀ i,w i * conj (w i) = 1)
    (h1 : ∑ i,w i = 0) (h2 : ∑ i,w i ^ 2 = 5/13) :
    (∑ i,w i ^ 3)*conj (∑ i,w i ^ 3) = 225/676 := by
  have hp : prod5 w * conj (prod5 w) = 1 := by
    simp only [prod5,map_mul]
    rw [mul_mul_mul_comm,hu,mul_one,mul_mul_mul_comm,hu,mul_one,
      mul_mul_mul_comm,hu,mul_one,mul_mul_mul_comm,hu,hu,one_mul]
  obtain ⟨he,ht⟩ := newton w h1 h2
  rw [ht,← reciprocal w hu,he]
  simp only [map_mul,map_div₀,map_neg,map_ofNat]
  linear_combination (225/676)*hp

def K (x y : Vec5) : Mat := fun i j => x i*x j + y i*y j

structure Circle (x y : Vec5) : Prop where
  un : ∀ i,x i^2 + y i^2 = 1
  cx : ∑ i,x i = 0
  cy : ∑ i,y i = 0
  xx : ∑ i,x i^2 = 35/13
  yy : ∑ i,y i^2 = 30/13
  xy : ∑ i,x i*y i = 0

lemma angles (h : Moments g z) :
    ∃ x y,Circle x y ∧ ∀ i j,15*g i j =
      (if i = j then 35 else 0) - 7 - 13*K x y i j := by
  obtain ⟨v,hv,hc,hz,hs⟩ := factor h
  let a : ℝ := Real.sqrt (5/13)
  let b : ℝ := Real.sqrt (90/13)
  have ha : a^2 = 5/13 := Real.sq_sqrt (by norm_num)
  have hb : b^2 = 90/13 := Real.sq_sqrt (by norm_num)
  let x : Vec5 := fun i => a*v i
  let y : Vec5 := fun i => b*z i
  have hg (i j : J) : 15*g i j = (if i = j then 35 else 0) - 7 - 13*K x y i j := by
    have hr := hv i j
    unfold R at hr
    unfold K x y
    split_ifs at hr ⊢ <;>
      linear_combination -5*hr + 13*v i*v j*ha + 13*z i*z j*hb
  refine ⟨x,y,⟨fun i => ?_,?_,?_,?_,?_,?_⟩,hg⟩
  · have hd := hg i i
    rw [h.diag,ite_eq_left rfl,K] at hd
    linarith
  · simp only [x,← Finset.mul_sum,hc,mul_zero]
  · simp only [y,← Finset.mul_sum,h.cz,mul_zero]
  · simp only [x,mul_pow,ha,← Finset.mul_sum,sq (v _),hs]
    norm_num
  · simp only [y,mul_pow,hb,← Finset.mul_sum,sq (z _),h.zz]
    norm_num
  · simp only [x,y,mul_mul_mul_comm a _ b,← Finset.mul_sum,hz,mul_zero]

variable {x y : Vec5}

def wave (x y : Vec5) (i : J) : ℂ := x i + (y i : ℂ) * Complex.I

lemma wave_third (h : Circle x y) :
    (∑ i,wave x y i ^ 3)*conj (∑ i,wave x y i ^ 3) = 225/676 := by
  apply cube_sum
  · intro i
    apply Complex.ext
    · simp [wave]
      nlinarith [h.un i]
    · simp [wave]
      ring
  · apply Complex.ext <;> simp [wave,Complex.re_sum,Complex.im_sum,h.cx,h.cy]
  · have he (i : J) : wave x y i ^ 2 =
        ((x i^2 - y i^2:ℝ):ℂ) + 2 * ((x i*y i:ℝ):ℂ) * Complex.I := by
      apply Complex.ext <;> simp [wave,pow_two]
      ring
    simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
      ← Complex.ofReal_sum,Finset.sum_sub_distrib,h.xx,h.yy,h.xy]
    norm_num

lemma cosine_1 (h : Circle x y) : ∑ i,∑ j,K x y i j = 0 := by
  simp only [K,Finset.sum_add_distrib,← Finset.mul_sum,h.cx,h.cy,mul_zero,
    add_zero,Finset.sum_const_zero]

lemma cosine_2 (h : Circle x y) : ∑ i,∑ j,K x y i j ^ 2 = 2125/169 := by
  have he (i j : J) : K x y i j ^ 2 = x i^2 * x j^2 +
      y i^2 * y j^2 + 2 * (x i*y i) * (x j*y j) := by unfold K; ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,h.xx,h.yy,h.xy,mul_zero,
    add_zero,← Finset.sum_mul]
  norm_num

lemma cosine_3 (h : Circle x y) : ∑ i,∑ j,K x y i j ^ 3 = 225/2704 := by
  let c (i : J) := x i^3 - 3*x i*y i^2
  let s (i : J) := 3*x i^2*y i - y i^3
  have hw (i : J) : wave x y i ^ 3 = (c i:ℂ) + (s i:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [wave,c,s,pow_succ] <;> ring
  have hs : (∑ i,c i)^2 + (∑ i,s i)^2 = 225/676 := by
    have h3 := wave_third h
    simp only [hw,Finset.sum_add_distrib,← Finset.sum_mul,← Complex.ofReal_sum] at h3
    have he := congrArg Complex.re h3
    norm_num at he
    linarith
  have he (i j : J) : c i*c j + s i*s j = 4 * K x y i j ^ 3 - 3*K x y i j := by
    calc
      _ = 4 * K x y i j ^ 3 - 3*K x y i j*(x i^2+y i^2)*(x j^2+y j^2) := by
        unfold c s K
        ring
      _ = _ := by rw [h.un,h.un,mul_one,mul_one]
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => he i j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,cosine_1 h] at ht
  linarith

lemma total (h : Moments g z) : ∑ i,∑ j,g i j ^ 3 = 149/144 := by
  obtain ⟨x,y,hc,hg⟩ := angles h
  -- Only the diagonal needs the correction from -4/3 to 1.
  have he (i j : J) :
      g i j ^ 3 = (if i = j then 91/27 else 0) -
        (343 + 1911*K x y i j + 3549*K x y i j ^ 2 + 2197*K x y i j ^ 3)/3375 := by
    by_cases hij : i = j
    · subst j
      have hk : K x y i i = 1 := by simpa only [K,sq] using hc.un i
      rw [h.diag,ite_eq_left rfl,hk]
      norm_num
    · have hu := hg i j
      rw [ite_eq_right hij] at hu ⊢
      rw [show g i j = (-7-13*K x y i j)/15 by linarith]
      ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,
    ← Finset.mul_sum,Finset.sum_ite_eq,Finset.mem_univ,ite_true,cosine_1 hc,cosine_2 hc,
    cosine_3 hc,Finset.sum_const]
  norm_num [J]

end M319Aux

open M319Aux in
theorem verifiedM319 (hM303 : M303) : M319 := by
  intro X hx ho
  obtain ⟨u,Y,⟨i,hi⟩,hy,hr⟩ := remove_poles ho
  have hu : ‖u‖ = 1 := hi ▸ hx.1 i
  have hm : UnitPoints Y := fun k => by
    obtain ⟨j,hj⟩ := hy k
    exact hj ▸ hx.1 j
  have h := moments hx hu hm hr
  have hv (x : E) : ∑ j,⟪x,X j⟫ ^ 3 = ∑ j,⟪x,Y j⟫ ^ 3 := by
    rw [hr (fun t => ⟪x,t⟫ ^ 3),inner_neg_right]
    ring
  unfold cubeNorm dGram
  simp_rw [hv]
  rw [hr (fun t => ∑ j,⟪t,Y j⟫ ^ 3)]
  simp only [inner_neg_left,show ∀ t : ℝ,(-t)^3 = -(t^3) from fun t => by ring,
    Finset.sum_neg_distrib,← add_assoc,add_neg_cancel,zero_add]
  exact total h

end Sphere.Proofs
