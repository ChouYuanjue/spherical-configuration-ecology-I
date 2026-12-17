import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Sphere.Proofs
open Sphere.Tasks

namespace M432Work

private lemma positive {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (hp : ∀ x, 0 ≤ x → 0 ≤ g x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  rcases hx.eq_or_lt with h | h
  · rw [←h,hz]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  have hn := hp c hc.1.le
  rw [he,hz,sub_zero,sub_zero,le_div_iff₀ h,zero_mul] at hn
  exact hn

private lemma estimate {f g j : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (j x) x) (A B : ℝ) (hj : ∀ x, 0 ≤ x → -A-B*x ≤ j x) :
    f 0 + deriv f 0 - (A/2+B/6) ≤ f 1 := by
  let G := fun x => g x-g 0+A*x+B/2*x^2
  let F := fun x => f x-f 0-g 0*x+A/2*x^2+B/6*x^3
  have dG (x : ℝ) : HasDerivAt G (j x+A+B*x) x := by
    have e := ((hg x).sub_const (g 0)).add ((hasDerivAt_id' x).const_mul A)
    exact (e.add ((hasDerivAt_pow 2 x).const_mul (B/2))).congr_deriv (by norm_num; ring)
  have dF (x : ℝ) : HasDerivAt F (G x) x := by
    have e := ((hf x).sub_const (f 0)).sub ((hasDerivAt_id' x).const_mul (g 0))
    have k := e.add ((hasDerivAt_pow 2 x).const_mul (A/2))
    exact (k.add ((hasDerivAt_pow 3 x).const_mul (B/6))).congr_deriv (by unfold G; norm_num; ring)
  have h := positive dF (by simp [F]) (positive dG (by simp [G])
    (fun x h => by linarith [hj x h])) 1 zero_le_one
  rw [(hf 0).deriv]
  unfold F at h
  linarith

private lemma endpoint {R x m c L : ℝ} (hx : |x| ≤ R)
    (hp : m*R+c ≤ L) (hn : m*(-R)+c ≤ L) : m*x+c ≤ L := by
  rcases le_total 0 m with h | h
  · exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (abs_le.mp hx).2 h) _) hp
  · exact le_trans (add_le_add_left (mul_le_mul_of_nonpos_left (abs_le.mp hx).1 h) _) hn

/-- The three mixed products have common signs; reversing all three
    coordinates does not change the quadratic expression. -/
private lemma mixed (a b c x y z R S W : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W) :
    a*x*y+b*x*z+c*y*z ≤
      max (a*R*S+|b*R*W+c*S*W|) (-(a*R*S)+|b*R*W-c*S*W|) := by
  let L := max (a*R*S+|b*R*W+c*S*W|) (-(a*R*S)+|b*R*W-c*S*W|)
  have h (y z : ℝ) (hy : |y| ≤ S) (hz : |z| ≤ W) :
      a*R*y+b*R*z+c*y*z ≤ L := by
    rw [show a*R*y+b*R*z+c*y*z = (a*R+c*z)*y+b*R*z by ring]
    apply endpoint hy
    · refine le_trans ?_ (le_max_left _ _)
      rw [←add_mul]
      have hv : (b*R+c*S)*z ≤ |(b*R+c*S)*W| := by
        apply (le_abs_self _).trans
        rw [abs_mul,abs_mul,abs_of_nonneg ((abs_nonneg _).trans hz)]
        exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [←sub_mul]
      have hv : (b*R-c*S)*z ≤ |(b*R-c*S)*W| := by
        apply (le_abs_self _).trans
        rw [abs_mul,abs_mul,abs_of_nonneg ((abs_nonneg _).trans hz)]
        exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      linarith
  rw [show a*x*y+b*x*z+c*y*z = (a*y+b*z)*x+c*y*z by ring]
  apply endpoint hx
  · linarith only [h y z hy hz]
  · linarith only [h (-y) (-z) (by simpa using hy) (by simpa using hz)]

private noncomputable def path (s t v w u x y z h : ℝ) :=
  angleDot s t (v+h*x) (w+h*y) (u+h*z)

private lemma bound (s t v w u : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |angleDot s t v w u| ≤ 1 := by
  let a := t*Real.cos w*Real.cos u
  let b := s*Real.sin w
  have ha : |a| ≤ |Real.cos w| := by
    unfold a
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one u)).trans
      (mul_le_of_le_one_left (abs_nonneg _) ht)
  have hb : |b| ≤ |Real.sin w| := by
    unfold b
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  have hc : a^2+b^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
    have k := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,sq_abs] at h k
    linarith [Real.sin_sq_add_cos_sq w]
  have e : angleDot s t v w u = a*Real.cos v+b*Real.sin v := by unfold angleDot a b; ring
  rw [e,abs_le]
  constructor
  · nlinarith [Real.sin_sq_add_cos_sq v,sq_nonneg (a+Real.cos v),sq_nonneg (b+Real.sin v)]
  · nlinarith [Real.sin_sq_add_cos_sq v,sq_nonneg (a-Real.cos v),sq_nonneg (b-Real.sin v)]

private noncomputable def velocity (s t v w u x y z h : ℝ) :=
  x*path s t (v+Real.pi/2) w u x y z h + y*path s t v (w+Real.pi/2) u x y z h +
    z*path 0 t v w (u+Real.pi/2) x y z h

private noncomputable def quad (x y z a b c d e : ℝ) :=
  -(x^2+y^2)*a-z^2*b+2*x*y*c+2*x*z*d+2*y*z*e

private noncomputable def accel (s t v w u x y z h : ℝ) :=
  quad x y z (path s t v w u x y z h) (path 0 t v w u x y z h)
    (path s t (v+Real.pi/2) (w+Real.pi/2) u x y z h)
    (path 0 t (v+Real.pi/2) w (u+Real.pi/2) x y z h)
    (path 0 t v (w+Real.pi/2) (u+Real.pi/2) x y z h)

private lemma dpath (s t v w u x y z h : ℝ) :
    HasDerivAt (path s t v w u x y z) (velocity s t v w u x y z h) h := by
  have p (a b : ℝ) := ((hasDerivAt_id' h).mul_const b).const_add a
  have m := ((((p v x).cos.const_mul t).mul (p w y).cos).mul (p u z).cos)
  have n := ((p v x).sin.const_mul s).mul (p w y).sin
  refine (m.add n).congr_deriv ?_
  have id (a b : ℝ) : a+Real.pi/2+h*b = a+h*b+Real.pi/2 := by ring
  unfold velocity path angleDot
  rw [id v x,id w y,id u z]
  simp only [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Pi.mul_apply]
  ring

private lemma dvel (s t v w u x y z h : ℝ) :
    HasDerivAt (velocity s t v w u x y z) (accel s t v w u x y z h) h := by
  have m := (dpath s t (v+Real.pi/2) w u x y z h).const_mul x
  have n := (dpath s t v (w+Real.pi/2) u x y z h).const_mul y
  have p := (dpath 0 t v w (u+Real.pi/2) x y z h).const_mul z
  refine ((m.add n).add p).congr_deriv ?_
  have h₁ : path s t (v+Real.pi/2+Real.pi/2) w u x y z h = -path s t v w u x y z h := by
    unfold path angleDot
    rw [show v+Real.pi/2+Real.pi/2+h*x = v+h*x+Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have h₂ : path s t v (w+Real.pi/2+Real.pi/2) u x y z h = -path s t v w u x y z h := by
    unfold path angleDot
    rw [show w+Real.pi/2+Real.pi/2+h*y = w+h*y+Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have h₃ : path 0 t v w (u+Real.pi/2+Real.pi/2) x y z h = -path 0 t v w u x y z h := by
    unfold path angleDot
    rw [show u+Real.pi/2+Real.pi/2+h*z = u+h*z+Real.pi by ring,Real.cos_add_pi]
    ring
  unfold velocity accel quad
  rw [h₁,h₂,h₃]
  ring

private lemma small (s t v w u x y z : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (h : ℝ) (hh : 0 ≤ h) :
    |path s t v w u x y z h - path s t v w u x y z 0| ≤ (|x|+|y|+|z|)*h := by
  rcases hh.eq_or_lt with e | e
  · rw [←e,sub_self,abs_zero,mul_zero]
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope _ _ e
    (fun h _ => (dpath s t v w u x y z h).continuousAt.continuousWithinAt)
    (fun h _ => dpath s t v w u x y z h)
  rw [sub_zero] at hc'
  rw [←div_le_iff₀ e,show |path s t v w u x y z h - path s t v w u x y z 0|/h =
      |velocity s t v w u x y z c| by rw [hc',abs_div,abs_of_pos e]]
  unfold velocity
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (bound _ _ _ _ _ hs ht)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (bound _ _ _ _ _ hs ht)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (bound _ _ _ _ _ (by simp) ht)

private lemma qbound (x y z a b c d e M : ℝ)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) (he : |e| ≤ M) :
    |quad x y z a b c d e| ≤ (|x|+|y|+|z|)^2*M := by
  have hp (u v : ℝ) (hv : |v| ≤ M) : |u*v| ≤ |u| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  unfold quad
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add (abs_add_le _ _) (hp _ _ he)) ?_
  refine le_trans (add_le_add (add_le_add (abs_add_le _ _) (hp _ _ hd)) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (add_le_add (abs_sub _ _) (hp _ _ hc)) le_rfl) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (add_le_add
    (add_le_add (hp _ _ ha) (hp _ _ hb)) le_rfl) le_rfl) le_rfl) ?_
  rw [abs_neg,abs_of_nonneg (show 0 ≤ x^2+y^2 by positivity)]
  simp only [abs_mul,abs_pow,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [←sq_abs x,←sq_abs y]
  exact le_of_eq (by ring)

private lemma uniform (s t v w u x y z h : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    -(|x|+|y|+|z|)^2 ≤ accel s t v w u x y z h := by
  have h₀ : |(0:ℝ)| ≤ 1 := by simp
  have limit (s v w u : ℝ) (hs : |s| ≤ 1) : |path s t v w u x y z h| ≤ 1 :=
    bound _ _ _ _ _ hs ht
  unfold accel
  have e := qbound x y z _ _ _ _ _ 1 (limit s v w u hs) (limit 0 v w u h₀)
    (limit s (v+Real.pi/2) (w+Real.pi/2) u hs)
    (limit 0 (v+Real.pi/2) w (u+Real.pi/2) h₀)
    (limit 0 v (w+Real.pi/2) (u+Real.pi/2) h₀)
  rw [mul_one] at e
  exact (abs_le.mp e).1

private lemma error (s t v w u x y z h : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hh : 0 ≤ h) :
    accel s t v w u x y z 0 - (|x|+|y|+|z|)^3*h ≤ accel s t v w u x y z h := by
  have h₀ : |(0:ℝ)| ≤ 1 := by simp
  have limit (s v w u : ℝ) (hs : |s| ≤ 1) := small s t v w u x y z hs ht h hh
  have e := qbound x y z _ _ _ _ _ _ (limit s v w u hs) (limit 0 v w u h₀)
    (limit s (v+Real.pi/2) (w+Real.pi/2) u hs)
    (limit 0 (v+Real.pi/2) w (u+Real.pi/2) h₀)
    (limit 0 v (w+Real.pi/2) (u+Real.pi/2) h₀)
  have hl := (abs_le.mp e).1
  unfold accel quad
  unfold quad at hl
  linarith only [hl]

private lemma center (s t v w u x y z R S W : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W) :
    let f := path s t v w u x y z
    let a := -(t*Real.sin v*Real.sin w*Real.cos u+s*Real.cos v*Real.cos w)*R*S
    let b := -t*Real.sin v*Real.cos w*Real.sin u*R*W
    let c := -t*Real.cos v*Real.sin w*Real.sin u*S*W;
    -accel s t v w u x y z 0/2 ≤
      (R^2+S^2)*max 0 (f 0)/2 + W^2*max 0 (t*Real.cos v*Real.cos w*Real.cos u)/2 +
      max (a+|b+c|) (-a+|b-c|) := by
  intro f a b c
  have sqx := (sq_abs x).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have sqy := (sq_abs y).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hy 2)
  have sqz := (sq_abs z).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hz 2)
  have h₁ := mul_le_mul_of_nonneg (add_le_add sqx sqy) (le_max_right 0 (f 0))
    (by positivity) (le_max_left _ _)
  have h₂ := mul_le_mul_of_nonneg sqz (le_max_right 0 (t*Real.cos v*Real.cos w*Real.cos u))
    (by positivity) (le_max_left _ _)
  have h₃ := mixed (-(t*Real.sin v*Real.sin w*Real.cos u+s*Real.cos v*Real.cos w))
    (-t*Real.sin v*Real.cos w*Real.sin u) (-t*Real.cos v*Real.sin w*Real.sin u)
    x y z R S W hx hy hz
  unfold f path angleDot at h₁
  unfold f accel quad path angleDot a b c
  simp only [zero_mul,add_zero,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two] at h₁ ⊢
  linarith only [h₁,h₂,h₃]

end M432Work

open M432Work

theorem verifiedM432 : M432 := by
  intro s t v w u x y z R S W hs ht hx hy hz f D a b c L
  have hs' : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  have ht' : |t| ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
  have hd : |x|+|y|+|z| ≤ D := add_le_add (add_le_add hx hy) hz
  have h₂ := pow_le_pow_left₀ (by positivity) hd 2
  have h₃ := pow_le_pow_left₀ (by positivity) hd 3
  have df := dpath s t v w u x y z
  have dg := dvel s t v w u x y z
  apply sub_le_iff_le_add.mpr
  rw [add_min]
  refine le_min ?_ ?_
  · have h := estimate df dg (D^2) 0 (fun r _ => by
      linarith only [h₂,uniform s t v w u x y z r hs' ht'])
    rw [zero_div,add_zero] at h
    exact sub_le_iff_le_add.mp h
  · have h := estimate df dg (-accel s t v w u x y z 0) (D^3) (fun r hr => by
      linarith only [mul_le_mul_of_nonneg_right h₃ hr,error s t v w u x y z r hs' ht' hr])
    exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl
      (add_le_add (center s t v w u x y z R S W hx hy hz) le_rfl))

end Sphere.Proofs
