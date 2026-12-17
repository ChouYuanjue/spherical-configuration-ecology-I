import SphereTasks.Part4
import SphereTasks.Part7
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace Topology

namespace M707Work

private noncomputable def orbit (x : ℝ) := 2*x^2-1
private noncomputable def nearDot (x y : ℝ) := rimRadius x * rimRadius y - x*y
private noncomputable def farDot (x y : ℝ) := -rimRadius x * rimRadius y - x*y

private lemma radius_sq {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    rimRadius x^2 = 1-x^2 := Real.sq_sqrt (by nlinarith)

private lemma radius_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    0 < rimRadius x := Real.sqrt_pos.mpr (by nlinarith)

private lemma radius_neg (x : ℝ) : rimRadius (-x) = rimRadius x := by
  simp [rimRadius]

private lemma coord (x y : E) :
    ⟪x, y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private structure Region (a b c d : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  c0 : 0 < c
  d0 : 0 < d
  a1 : a < 1
  b1 : b < 1
  c1 : c < 1
  d1 : d < 1
  ba : b ≤ a
  cd : c ≤ d
  da : d ≤ a
  cb : c < b
  a2 : a^2 ≤ 7/10
  ab : nearDot a b ≤ 2/5
  dc : nearDot d c ≤ 2/5

private lemma region {a b c d : ℝ} (hb : heightBox a b c d)
    (hm : MaxLe (signedHeights a b c d) (2/5)) (h1 : b ≤ a) (h2 : c ≤ d)
    (h3 : d ≤ a) (h4 : c < b) : Region a b c d := by
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := hb
  have h01 := hm 0 1 (by decide)
  have h02 := hm 0 2 (by decide)
  have h46 := hm 4 6 (by decide)
  norm_num [signedHeights, fourHeights, coord, xyz, radius_neg] at h01 h02 h46
  refine ⟨ha,hb,hc,hd,ha',hb',hc',hd',h1,h2,h3,h4,?_,?_,?_⟩
  · linarith [radius_sq ha ha']
  · unfold nearDot
    linarith
  · unfold nearDot
    linarith

private lemma near_le {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ x) (hv' : v ≤ y) : nearDot x y ≤ nearDot u v := by
  have hr : rimRadius x ≤ rimRadius u :=
    Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hu.le hu' 2) _)
  have hs : rimRadius y ≤ rimRadius v :=
    Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hv.le hv' 2) _)
  exact sub_le_sub (mul_le_mul hr hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul hu' hv' hv.le (hu.le.trans hu'))

private lemma Region.dc5 {a b c d : ℝ} (r : Region a b c d) : d/5 ≤ c := by
  have dr : d^2 ≤ 7/10 := (pow_le_pow_left₀ r.d0.le r.da 2).trans r.a2
  have hh : rimRadius d * rimRadius c ≤ 2/5 + d*c := by
    have h := r.dc
    unfold nearDot at h
    linarith
  have hs := pow_le_pow_left₀ (mul_pos (radius_pos r.d0 r.d1) (radius_pos r.c0 r.c1)).le hh 2
  rw [mul_pow, radius_sq r.d0 r.d1, radius_sq r.c0 r.c1] at hs
  by_contra! h
  linarith [pow_lt_pow_left₀ h r.c0.le (by decide : 2 ≠ 0),
    mul_lt_mul_of_pos_left h r.d0]

private noncomputable def shift (a b c d : ℝ) :=
  if a-d < b-c then ((a-b)+(d-c))/4 else 0

private structure Shift (a b c d k : ℝ) : Prop where
  k0 : 0 ≤ k
  k1 : k ≤ 2*d/5
  branches : (k = 0 ∧ b-c ≤ a-d) ∨ (k = ((a-b)+(d-c))/4 ∧ a-d < b-c)

private lemma good_shift {a b c d : ℝ} (r : Region a b c d) : Shift a b c d (shift a b c d) := by
  unfold shift
  split
  · exact ⟨by linarith [r.ba, r.cd], by linarith [r.dc5], Or.inr ⟨rfl,by assumption⟩⟩
  · exact ⟨le_rfl, by linarith [r.d0], Or.inl ⟨rfl, by linarith⟩⟩

private lemma force_increasing (hM705 : M705) {a b c d k : ℝ}
    (r : Region a b c d) (s : Shift a b c d k) {n : ℕ} (hn : 2 ≤ n) :
    planeForce n k d c < planeForce n k a b := by
  have h0 : a ≤ Real.sqrt (7/10) := (Real.le_sqrt r.a0.le (by norm_num)).mpr r.a2
  have hu : ∀ x ∈ Set.Icc d a, 0 < deriv (fun t => planeForce n k t c) x := by
    intro x hx
    exact (hM705 n k x c hn r.c0 (r.cd.trans hx.1) (hx.2.trans h0)
      ((near_le r.d0 r.c0 hx.1 le_rfl).trans r.dc) s.k0 (by linarith [s.k1,hx.1])).1
  have hv : ∀ y ∈ Set.Icc c b, 0 < deriv (fun t => planeForce n k a t) y := by
    intro y hy
    exact (hM705 n k a y hn (r.c0.trans_le hy.1) (hy.2.trans r.ba) h0
      ((near_le r.d0 r.c0 r.da hy.1).trans r.dc) s.k0 (by linarith [s.k1,r.da])).2
  have hm {u v : ℝ} {f : ℝ → ℝ} (h : ∀ x ∈ Set.Icc u v, 0 < deriv f x) :
      StrictMonoOn f (Set.Icc u v) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (differentiableAt_of_deriv_ne_zero (h x hx).ne').continuousAt.continuousWithinAt)
      (fun x hx => h x (interior_subset hx))
  exact ((hm hu).monotoneOn ⟨le_rfl,r.da⟩ ⟨r.da,le_rfl⟩ r.da).trans_lt
    ((hm hv) ⟨le_rfl,r.cb.le⟩ ⟨r.cb.le,le_rfl⟩ r.cb)

private noncomputable def crossForce (n : ℕ) (k a b c d : ℝ) :=
  -k*(a+c)*(1+a*c)^n+k*(b+d)*(1+b*d)^n-k*(a-d)*(1-a*d)^n+k*(b-c)*(1-b*c)^n

private lemma cross_nonneg {a b c d k : ℝ} (r : Region a b c d) (s : Shift a b c d k) (n : ℕ) :
    0 ≤ crossForce n k a b c d := by
  unfold crossForce
  rcases s.branches with ⟨rfl,_⟩ | ⟨_,h⟩
  · simp
  have hx := sub_nonneg.mpr r.da
  have hy := sub_pos.mpr r.cb
  have h1 : a*c ≤ b*d := by
    linarith only [mul_nonneg (sub_nonneg.mpr r.cd) hx, mul_lt_mul_of_pos_left h r.d0]
  have h2 := mul_le_mul r.ba r.cd r.c0.le r.a0.le
  have h3 : a*d ≤ 1 := by
    linarith [mul_le_mul r.a1.le r.d1.le r.d0.le zero_le_one]
  have h4 : 1-a*d ≤ 1-b*c := sub_le_sub_left h2 _
  have hk := s.k0
  have ha := r.a0
  have hc := r.c0
  have H1 : k*(a+c)*(1+a*c)^n ≤ k*(b+d)*(1+b*d)^n := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hk)
      (pow_le_pow_left₀ (by positivity) (by linarith) n) (by positivity)
      (mul_nonneg hk (add_pos r.b0 r.d0).le)
  have H2 : k*(a-d)*(1-a*d)^n ≤ k*(b-c)*(1-b*c)^n := by
    have h5 := sub_nonneg.mpr h3
    exact mul_le_mul (mul_le_mul_of_nonneg_left h.le hk)
      (pow_le_pow_left₀ h5 h4 n) (pow_nonneg h5 _) (mul_nonneg hk hy.le)
  linarith only [H1,H2]

private lemma force_zero {u v : ℝ} (k : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hu' : u < 1) (hv' : v < 1) :
    planeForce 0 k u v = (u-v)*(u-v-2*k) := by
  have hr := radius_pos hu hu'
  have hs := radius_pos hv hv'
  simp only [planeForce, pow_zero]
  field_simp
  ring

private lemma force_one {u v : ℝ} (k : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hu' : u < 1) (hv' : v < 1) :
    planeForce 1 k u v - planeForce 0 k u v =
      2*(u^2+v^2-1)*(u^2+v^2-k*(u-v)) := by
  let r := rimRadius u
  let s := rimRadius v
  have hr : 0 < r := radius_pos hu hu'
  have hs : 0 < s := radius_pos hv hv'
  calc
    _ = u*(u-k)*(2*u^2-1)+v*(v+k)*(2*v^2-1) -
          u*s^2*(u-k) - v*r^2*(v+k) + (u*(v+k)+v*(u-k))*u*v := by
      simp only [planeForce, pow_zero, pow_one]
      unfold r s at *
      field_simp
      ring
    _ = _ := by
      unfold r s
      rw [radius_sq hu hu', radius_sq hv hv']
      ring

private noncomputable def response (n : ℕ) (k a b c d : ℝ) :=
  planeForce n k a b - planeForce n k d c + crossForce n k a b c d

private lemma response_zero {a b c d k : ℝ} (r : Region a b c d) (s : Shift a b c d k) :
    0 ≤ response 0 k a b c d := by
  unfold response
  rw [force_zero k r.a0 r.b0 r.a1 r.b1, force_zero k r.d0 r.c0 r.d1 r.c1]
  have h : 0 ≤ (a-d-(b-c))*((a-b)+(d-c)-4*k) := by
    rcases s.branches with ⟨hk, h⟩ | ⟨hk, _⟩
    · exact mul_nonneg (sub_nonneg.mpr h) (by linarith [r.ba,r.cd])
    · rw [hk]
      ring_nf
      exact le_rfl
  simp only [crossForce, pow_zero]
  linarith

private lemma response_one (hM701 : M701) {a b c d k : ℝ}
    (r : Region a b c d) (s : Shift a b c d k) : 0 < response 1 k a b c d := by
  let U := a^2+b^2
  let V := d^2+c^2
  let W := U+V
  let B := 2*(W-1)-k*((a-b)+(d-c))/2
  have hu : 3/5+2/7*(a-b)^2 ≤ U := by
    have h := hM701.2 a b (2/5) r.a0.le r.a1.le r.b0.le r.b1.le
      (by norm_num) le_rfl r.ab
    unfold U
    linarith
  have hv : 3/5+2/7*(d-c)^2 ≤ V := by
    have h := hM701.2 d c (2/5) r.d0.le r.d1.le r.c0.le r.c1.le
      (by norm_num) le_rfl r.dc
    unfold V
    linarith
  have hW : 6/5 ≤ W := by unfold W; linarith [sq_nonneg (a-b), sq_nonneg (d-c)]
  have hs : k ≤ ((a-b)+(d-c))/4 := by
    rcases s.branches with ⟨h,_⟩ | ⟨h,_⟩ <;> linarith [r.ba,r.cd]
  have hB : 2/5 ≤ B := by
    unfold B W
    have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ (a-b)+(d-c) by linarith [r.ba,r.cd])
    linarith only [h, hu, hv, sq_nonneg ((a-b)-(d-c)), sq_nonneg (a-b), sq_nonneg (d-c)]
  have hy := sub_pos.mpr r.cb
  have hX : 0 ≤ k*((b-c)-(a-d)) := by
    rcases s.branches with ⟨h,_⟩ | ⟨_,h⟩
    · simp [h]
    · exact mul_nonneg s.k0 (sub_pos.mpr h).le
  have hdiff : 2*d/5*(b-c) ≤ U-V := by
    have hbc : 2*d/5 ≤ b+c := by linarith [r.dc5,r.cb]
    unfold U V
    linarith only [mul_le_mul_of_nonneg_right hbc hy.le,
      mul_nonneg (add_pos r.a0 r.d0).le (sub_nonneg.mpr r.da)]
  have hpos : 0 < (U-V)*B + k*((b-c)-(a-d))*(3*W/2-2) := by
    have hleft := mul_le_mul hdiff hB (by norm_num : (0:ℝ) ≤ 2/5)
      ((mul_pos (by linarith [r.d0]) hy).le.trans hdiff)
    have hright := mul_le_mul_of_nonneg_left (show -1/5 ≤ 3*W/2-2 by linarith) hX
    linarith only [hleft, hright, mul_le_mul_of_nonneg_right s.k1 hy.le,
       mul_nonneg s.k0 (sub_nonneg.mpr r.da), mul_pos r.d0 hy]
  have he : response 1 k a b c d - response 0 k a b c d =
      (U-V)*B + k*((b-c)-(a-d))*(3*W/2-2) := by
    unfold B W U V response crossForce
    simp only [pow_zero, pow_one]
    linear_combination (force_one k r.a0 r.b0 r.a1 r.b1) - (force_one k r.d0 r.c0 r.d1 r.c1)
  linarith only [he,hpos,response_zero r s]

private lemma response_nonneg (hM701 : M701) (hM705 : M705)
    {a b c d k : ℝ} (r : Region a b c d) (s : Shift a b c d k) (n : ℕ) :
    0 ≤ response n k a b c d := by
  rcases n with _ | _ | n
  · exact response_zero r s
  · exact (response_one hM701 r s).le
  · exact add_nonneg (sub_nonneg.mpr (force_increasing hM705 r s (by omega)).le)
      (cross_nonneg r s _ )

private noncomputable def face (f : ℝ → ℝ) (u v : ℝ) :=
  f (orbit u)+f (orbit v)+2*f (nearDot u v)+2*f (farDot u v)

private noncomputable def cross (f : ℝ → ℝ) (a b c d : ℝ) :=
  f (a*c) + f (b*d) + f (-(a*d)) + f (-(b*c))

set_option maxHeartbeats 2500000 in
private lemma decomposition (f : ℝ → ℝ) {a b c d : ℝ} (hb : heightBox a b c d) :
    Energy (dot f) (signedHeights a b c d) =
      face f a b + face f d c + 4*cross f a b c d := by
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := hb
  norm_num [Energy, dot, Finset.sum_filter, Fin.sum_univ_eight, signedHeights,
    fourHeights, coord, xyz, radius_neg, face, cross, orbit, nearDot, farDot]
  ring_nf
  simp only [radius_sq ha ha', radius_sq hb hb', radius_sq hc hc', radius_sq hd hd']
  ring_nf

private abbrev admissible (x : ℝ) := x ∈ Set.Ico (-1:ℝ) 1

private structure Pair (u v : ℝ) : Prop where
  u0 : 0 < u
  v0 : 0 < v
  u1 : u < 1
  v1 : v < 1
  hi : nearDot u v ≤ 2/5

private lemma Pair.near {u v : ℝ} (p : Pair u v) : admissible (nearDot u v) := by
  have h := mul_pos (radius_pos p.u0 p.u1) (radius_pos p.v0 p.v1)
  have h1 := mul_lt_mul_of_pos_right p.u1 p.v0
  exact ⟨by unfold nearDot; linarith [p.v1], p.hi.trans_lt (by norm_num)⟩

private lemma Pair.far {u v : ℝ} (p : Pair u v) : admissible (farDot u v) := by
  have hh := sq_nonneg (rimRadius u - rimRadius v)
  have hr := radius_sq p.u0 p.u1
  have hs := radius_sq p.v0 p.v1
  have hm := mul_pos (radius_pos p.u0 p.u1) (radius_pos p.v0 p.v1)
  unfold admissible farDot
  exact ⟨by linarith [sq_nonneg (u-v)], by linarith [mul_pos p.u0 p.v0]⟩

private lemma orbit_mem {u : ℝ} (hu : 0 < u) (hu' : u < 1) : admissible (orbit u) := by
  unfold admissible orbit
  exact ⟨by nlinarith, by nlinarith⟩

private lemma product_mem {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hu' : u < 1) (hv' : v < 1) :
    admissible (u*v) ∧ admissible (-(u*v)) := by
  have h := mul_pos hu hv
  have h1 := mul_lt_mul_of_pos_right hu' hv
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private noncomputable def C (u v k : ℝ) :=
  (u*rimRadius v+v*rimRadius u)*((u-k)/rimRadius u+(v+k)/rimRadius v)
private noncomputable def D (u v k : ℝ) :=
  (u*rimRadius v-v*rimRadius u)*((u-k)/rimRadius u-(v+k)/rimRadius v)

private noncomputable def faceVar (g : ℝ → ℝ) (u v k : ℝ) :=
  u*(u-k)*g (orbit u) + v*(v+k)*g (orbit v) - C u v k/2*g (nearDot u v) +
    D u v k/2*g (farDot u v)

private noncomputable def crossVar (g : ℝ → ℝ) (a b c d k : ℝ) :=
  -k*(a+c)*g (a*c) + k*(b+d)*g (b*d) - k*(a-d)*g (-(a*d)) + k*(b-c)*g (-(b*c))

private abbrev Expansion (w : ℕ → ℝ) (g : ℝ → ℝ) :=
  ∀ x, admissible x → HasSum (fun n => w n*(1+x)^n) (g x)

private lemma face_expansion {u v : ℝ} (p : Pair u v) {w : ℕ → ℝ} {g : ℝ → ℝ}
    (hh : Expansion w g) (k : ℝ) :
    HasSum (fun n => w n * planeForce n k u v) (faceVar g u v k) := by
  have hx := (hh _ (orbit_mem p.u0 p.u1)).mul_left (u*(u-k))
  have hy := (hh _ (orbit_mem p.v0 p.v1)).mul_left (v*(v+k))
  have hS := (hh _ p.near).mul_left (C u v k/2)
  have hT := (hh _ p.far).mul_left (D u v k/2)
  convert ((hx.add hy).sub hS).add hT using 1
  funext n
  simp only [planeForce, orbit, C, D, nearDot, farDot, add_sub_cancel, add_sub_assoc]
  ring_nf
  rfl

private lemma cross_expansion {a b c d : ℝ} (r : Region a b c d)
    {w : ℕ → ℝ} {g : ℝ → ℝ} (hh : Expansion w g) (k : ℝ) :
    HasSum (fun n => w n * crossForce n k a b c d) (crossVar g a b c d k) := by
  have h1 := (hh _ (product_mem r.a0 r.c0 r.a1 r.c1).1).mul_left (-k*(a+c))
  have h2 := (hh _ (product_mem r.b0 r.d0 r.b1 r.d1).1).mul_left (k*(b+d))
  have h3 := (hh _ (product_mem r.a0 r.d0 r.a1 r.d1).2).mul_left (k*(a-d))
  have h4 := (hh _ (product_mem r.b0 r.c0 r.b1 r.c1).2).mul_left (k*(b-c))
  convert ((h1.add h2).sub h3).add h4 using 1
  funext n
  unfold crossForce
  ring_nf
  rfl

private noncomputable def line (x h t : ℝ) := x+t*h
private lemma line_zero (x h : ℝ) : line x h 0 = x := by simp [line]
private lemma line_deriv (x h : ℝ) : HasDerivAt (line x h) h 0 := by
  exact (((hasDerivAt_id' (0:ℝ)).mul_const h).const_add x).congr_deriv (one_mul _)

private lemma rad_deriv {x : ℝ} (h : ℝ) (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (fun t => rimRadius (line x h t)) (-x*h/rimRadius x) 0 := by
  have hn : 1-line x h 0^2 ≠ 0 := by rw [line_zero]; nlinarith
  apply ((((line_deriv x h).fun_pow 2).const_sub 1).sqrt hn).congr_deriv
  rw [line_zero]
  unfold rimRadius
  norm_num
  ring

private lemma orbit_deriv (x h : ℝ) :
    HasDerivAt (fun t => orbit (line x h t)) (4*x*h) 0 := by
  apply ((((line_deriv x h).fun_pow 2).const_mul 2).sub_const 1).congr_deriv
  rw [line_zero]
  norm_num
  ring

private lemma plane_rules {u v : ℝ} (p : Pair u v) (k l : ℝ) :
    let x := line u (l*(u-k))
    let y := line v (l*(v+k))
    HasDerivAt (fun t => nearDot (x t) (y t)) (-l*C u v k) 0 ∧
    HasDerivAt (fun t => farDot (x t) (y t)) (l*D u v k) 0 := by
  intro x y
  have hR := rad_deriv (l*(u-k)) p.u0 p.u1
  have hS := rad_deriv (l*(v+k)) p.v0 p.v1
  have hm := (line_deriv u (l*(u-k))).fun_mul (line_deriv v (l*(v+k)))
  have hr := radius_pos p.u0 p.u1
  have hs := radius_pos p.v0 p.v1
  constructor
  · apply ((hR.fun_mul hS).fun_sub hm).congr_deriv
    simp only [line_zero, C]
    field_simp
    ring
  · apply ((hR.neg.fun_mul hS).fun_sub hm).congr_deriv
    simp only [line_zero, D, Pi.neg_apply]
    field_simp
    ring

private abbrev Regular (f : ℝ → ℝ) := ∀ x, admissible x → DifferentiableAt ℝ f x

private lemma compose {f : ℝ → ℝ} (hf : Regular f)
    {x : ℝ} (hx : admissible x) {g : ℝ → ℝ} {h : ℝ} (hg : HasDerivAt g h 0)
    (he : g 0 = x) : HasDerivAt (fun t => f (g t)) (deriv f x * h) 0 := by
  subst x
  exact (hf _ hx).hasDerivAt.comp 0 hg

private lemma face_rule {f : ℝ → ℝ} (hf : Regular f) {u v : ℝ} (p : Pair u v) (k l : ℝ) :
    HasDerivAt (fun t => face f (line u (l*(u-k)) t) (line v (l*(v+k)) t))
      (4*l*faceVar (deriv f) u v k) 0 := by
  obtain ⟨dS,dT⟩ := plane_rules p k l
  have h1 := compose hf (orbit_mem p.u0 p.u1) (orbit_deriv u (l*(u-k))) (by rw [line_zero])
  have h2 := compose hf (orbit_mem p.v0 p.v1) (orbit_deriv v (l*(v+k))) (by rw [line_zero])
  have h3 := (compose hf p.near dS (by simp only [line_zero])).const_mul 2
  have h4 := (compose hf p.far dT (by simp only [line_zero])).const_mul 2
  apply (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv
  unfold faceVar
  ring

private lemma cross_rule {f : ℝ → ℝ} (hf : Regular f) {a b c d : ℝ}
    (r : Region a b c d) (k : ℝ) :
    HasDerivAt (fun t => cross f (line a (a-k) t) (line b (b+k) t)
      (line c (-(c+k)) t) (line d (-(d-k)) t)) (crossVar (deriv f) a b c d k) 0 := by
  have da := line_deriv a (a-k)
  have db := line_deriv b (b+k)
  have dc := line_deriv c (-(c+k))
  have dd := line_deriv d (-(d-k))
  have h1 := compose hf (product_mem r.a0 r.c0 r.a1 r.c1).1
    (da.fun_mul dc) (by simp only [line_zero])
  have h2 := compose hf (product_mem r.b0 r.d0 r.b1 r.d1).1
    (db.fun_mul dd) (by simp only [line_zero])
  have h3 := compose hf (product_mem r.a0 r.d0 r.a1 r.d1).2
    (da.fun_mul dd).neg (by simp only [Pi.neg_apply, line_zero])
  have h4 := compose hf (product_mem r.b0 r.c0 r.b1 r.c1).2
    (db.fun_mul dc).neg (by simp only [Pi.neg_apply, line_zero])
  apply (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv
  unfold crossVar
  simp only [line_zero]
  ring

private lemma line_mem {x : ℝ} (hx : 0 < x) (hx' : x < 1) (u : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < line x u t ∧ line x u t < 1 := by
  have h := (line_deriv x u).continuousAt.tendsto
  rw [line_zero] at h
  exact (h.eventually_const_lt hx).and (h.eventually_lt_const hx')

private noncomputable def total (g : ℝ → ℝ) (a b c d k : ℝ) :=
  faceVar g a b k - faceVar g d c k + crossVar g a b c d k

private lemma variation {f : ℝ → ℝ} (hf : Regular f) {a b c d : ℝ}
    (r : Region a b c d) (k : ℝ) (hs : fourStationary f a b c d) :
    total (deriv f) a b c d k = 0 := by
  have h1 := face_rule hf (show Pair a b from ⟨r.a0,r.b0,r.a1,r.b1,r.ab⟩) k 1
  have h2 := face_rule hf (show Pair d c from ⟨r.d0,r.c0,r.d1,r.c1,r.dc⟩) k (-1)
  simp only [one_mul, neg_one_mul] at h1 h2
  have h3 := (cross_rule hf r k).const_mul 4
  have hd := (h1.fun_add h2).fun_add h3
  have h := hs (a-k) (b+k) (-(c+k)) (-(d-k))
  have he : (fun t => Energy (dot f) (signedHeights (line a (a-k) t)
      (line b (b+k) t) (line c (-(c+k)) t) (line d (-(d-k)) t))) =ᶠ[𝓝 (0:ℝ)]
      (fun t => face f (line a (a-k) t) (line b (b+k) t) +
        face f (line d (-(d-k)) t) (line c (-(c+k)) t) +
        4*cross f (line a (a-k) t) (line b (b+k) t)
          (line c (-(c+k)) t) (line d (-(d-k)) t)) := by
    filter_upwards [line_mem r.a0 r.a1 (a-k), line_mem r.b0 r.b1 (b+k),
      line_mem r.c0 r.c1 (-(c+k)), line_mem r.d0 r.d1 (-(d-k))]
      with t ha hb hc hd'
    exact decomposition f ⟨ha.1,hb.1,hc.1,hd'.1,ha.2,hb.2,hc.2,hd'.2⟩
  have hz := (hd.congr_of_eventuallyEq he).unique h
  unfold total
  linarith

private lemma total_positive (hM701 : M701) (hM705 : M705)
    {a b c d k : ℝ} (r : Region a b c d) (s : Shift a b c d k)
    {w : ℕ → ℝ} {g : ℝ → ℝ} (hw : ∀ n, 0 < w n) (hh : Expansion w g) :
    0 < total g a b c d k := by
  have hp := face_expansion (show Pair a b from ⟨r.a0,r.b0,r.a1,r.b1,r.ab⟩) hh k
  have hq := face_expansion (show Pair d c from ⟨r.d0,r.c0,r.d1,r.c1,r.dc⟩) hh k
  have he : HasSum (fun n => w n * response n k a b c d) (total g a b c d k) := by
    simpa only [response, total, mul_add, mul_sub] using (hp.sub hq).add (cross_expansion r hh k)
  rw [← he.tsum_eq]
  exact he.summable.tsum_pos
    (fun n => mul_nonneg (hw n).le (response_nonneg hM701 hM705 r s n))
    1 (mul_pos (hw _) (response_one hM701 r s))

end M707Work
open M707Work

theorem verifiedM707 (hM701 : M701) (hM705 : M705) (hM401 : M401) : M707 := by
  intro f a b c d hf hb hm hba hcd hda hcb hs
  have r := region hb hm hba hcd hda hcb
  obtain ⟨c₀,hpos,hser⟩ := hM401 f hf
  let w := fun n : ℕ => ((n : ℝ)+1)*c₀ (n+1)
  have hw (n) : 0 < w n := mul_pos (by positivity) (hpos _ (Nat.succ_pos n))
  have hex : Expansion w (deriv f) := fun x hx => (hser x hx).2
  have hreg : Regular f := by
    intro x hx
    have hp : 0 < deriv f x := by
      have h := hex x hx
      rw [← h.tsum_eq]
      exact h.summable.tsum_pos (fun n => mul_nonneg (hw n).le
        (pow_nonneg (by linarith [show -1 ≤ x from hx.1]) _)) 0 (by simpa using hw 0)
    exact differentiableAt_of_deriv_ne_zero hp.ne'
  exact (total_positive hM701 hM705 r (good_shift r) hw hex).ne'
    (variation hreg r _ hs)

end Sphere.Proofs
