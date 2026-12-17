import SphereTasks.Part7
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped Topology

namespace M705Work

-- Homogeneous polynomial identities adapted from the repository certificate
-- 论文全文/cert/lean/Plane.lean (revision 780a844, CC BY-NC 4.0).
private noncomputable def M (t : ℝ) := 25+20*t+25*t^2
private noncomputable def Bu (t q : ℝ) := 8*t^3+32*t^2+24*t+2*q*(3+2*t-t^2)
private noncomputable def Bv (t q : ℝ) := 24*t^2+32*t+8+2*q*(1-2*t-3*t^2)
private noncomputable def Eu (t q : ℝ) := 48*(1-t^3)-8*q*(5+3*t^2-2*t^3)
private noncomputable def Ev (t q : ℝ) := 48*(t^5-t^2)+8*q*(5*t^4+3*t^2-2*t)

private noncomputable def Pu (t q : ℝ) := -8*(1+t)*(M t)^2+21*M t*Bu t q+441*Eu t q
private noncomputable def Pv (t q : ℝ) := -8*(1+t)*(M t)^2+21*M t*Bv t q+441*Ev t q

private noncomputable def hom (t a b c d e f : ℝ) : ℝ :=
  let x := 5*(1-t)
  let y := 5*t-1
  a*x^5+b*x^4*y+c*x^3*y^2+d*x^2*y^3+e*x*y^4+f*y^5

private theorem hom_pos (t a b c d e f : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    0 < hom t a b c d e f := by
  unfold hom
  dsimp only
  have hx : 0 ≤ 5*(1-t) := by linarith
  have hy : 0 ≤ 5*t-1 := by linarith
  rcases lt_or_eq_of_le hu with h|h
  · have hx' : 0 < 5*(1-t) := by linarith
    positivity
  · have hy' : 0 < 5*t-1 := by linarith
    positivity


private theorem u_zero (t : ℝ) :
    400000 * Pu t 0 = hom t 6339600 31897800 64209600 63294000 30870000 6125000 := by
  unfold Pu M Bu Eu hom
  ring

private theorem u_zero_pos (t : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1) :
    0 < Pu t 0 := by
  have hp : 0 < hom t 6339600 31897800 64209600 63294000 30870000 6125000 := by
    apply hom_pos t _ _ _ _ _ _ hl hu <;> positivity
  rw [← u_zero] at hp
  linarith


private theorem u_max (t : ℝ) :
    400000 * Pu t (2/5) = hom t 4187520 21495240 43913520 43898400 22050000 4655000 := by
  unfold Pu M Bu Eu hom
  ring

private theorem u_max_pos (t : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1) :
    0 < Pu t (2/5) := by
  have hp : 0 < hom t 4187520 21495240 43913520 43898400 22050000 4655000 := by
    apply hom_pos t _ _ _ _ _ _ hl hu <;> positivity
  rw [← u_max] at hp
  linarith


private theorem v_zero (t : ℝ) :
    400000 * Pv t 0 = hom t 76896 1355400 2772000 3318000 5880000 6125000 := by
  unfold Pv M Bv Ev hom
  ring

private theorem v_zero_pos (t : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1) :
    0 < Pv t 0 := by
  have hp : 0 < hom t 76896 1355400 2772000 3318000 5880000 6125000 := by
    apply hom_pos t _ _ _ _ _ _ hl hu <;> positivity
  rw [← v_zero] at hp
  linarith


private theorem v_max (t : ℝ) :
    400000 * Pv t (2/5) = hom t 21456 367560 126000 1310400 7056000 7595000 := by
  unfold Pv M Bv Ev hom
  ring

private theorem v_max_pos (t : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1) :
    0 < Pv t (2/5) := by
  have hp : 0 < hom t 21456 367560 126000 1310400 7056000 7595000 := by
    apply hom_pos t _ _ _ _ _ _ hl hu <;> positivity
  rw [← v_max] at hp
  linarith

private theorem interpolate (x y q : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hq : 0 ≤ q) (hq' : q ≤ 2/5) :
    0 < (2-5*q)*x+5*q*y := by
  rcases lt_or_eq_of_le hq with h|h
  · have : 0 ≤ 2-5*q := by linarith
    positivity
  · rw [← h]
    ring_nf
    positivity

private theorem pu_pos (t q : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 2/5) : 0 < Pu t q := by
  have hp := interpolate _ _ _ (u_zero_pos t hl hu) (u_max_pos t hl hu) hq hq'
  have he : (2-5*q)*Pu t 0+5*q*Pu t (2/5) = 2*Pu t q := by
    unfold Pu Bu Eu
    ring
  rw [he] at hp
  linarith

private theorem pv_pos (t q : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 2/5) : 0 < Pv t q := by
  have hp := interpolate _ _ _ (v_zero_pos t hl hu) (v_max_pos t hl hu) hq hq'
  have he : (2-5*q)*Pv t 0+5*q*Pv t (2/5) = 2*Pv t q := by
    unfold Pv Bv Ev
    ring
  rw [he] at hp
  linarith

/-- Derivative in the first variable of the expression for 2F₂ after
    removing the square roots, by the product rule. -/
private noncomputable def firstDeriv (u v k : ℝ) : ℝ :=
  8*(5*u^4*(u-k)+u^5)
  -2*(2*v+k)*((1-u*v)^2+(1-u^2)*(1-v^2))
  -2*(v*(u-k)+u*(v+k))*(-2*v*(1-u*v)-2*u*(1-v^2))
  +4*v*(u*(1-v^2)*(u-k)+v*(1-u^2)*(v+k))
  -4*(1-u*v)*((1-v^2)*(2*u-k)-2*u*v*(v+k))

private theorem firstDeriv_u (u t q : ℝ) :
    firstDeriv u (u*t) (u*q) = u*(-8*(1+t)+u^2*Bu t q+u^4*Eu t q) := by
  unfold firstDeriv Bu Eu
  ring

private theorem firstDeriv_v (u t q : ℝ) :
    firstDeriv (u*t) u (-(u*q)) = u*(-8*(1+t)+u^2*Bv t q+u^4*Ev t q) := by
  unfold firstDeriv Bv Ev
  ring

private lemma t_bound {t : ℝ} (hl : 1/5 ≤ t) (hu : t ≤ 1) : t^2 - t^5 ≤ 1/3 := by
  have ht : 0 < t := by linarith
  have h := mul_nonneg (sq_nonneg (t-11/15))
    (show 0 ≤ t^3 + 22*t^2/15 + 121*t/75 + 1949/3375 by positivity)
  linarith only [h, hu]

private lemma e_bounds {t q : ℝ} (hl : 1/5 ≤ t) (hu : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 2/5) :
    -96/5 ≤ Eu t q ∧ -16*(1+t) ≤ Ev t q := by
  have ht : 0 < t := by linarith
  have h3 : t^3 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le hu 3
  have h6 : 5+3*t^2-2*t^3 ≤ 6 := by
    linarith [mul_nonneg (sq_nonneg (1-t)) (show 0 ≤ 1+2*t by positivity)]
  unfold Eu Ev
  constructor
  · linarith only [h3, hq', mul_le_mul_of_nonneg_left h6 hq]
  · have hp : 0 ≤ q*(5*t^4+3*t^2) := by positivity
    linarith only [t_bound hl hu, hp, mul_le_mul_of_nonneg_right hq' ht.le, ht]

-- Compare R(p)/p with R(21/M)/(21/M) by a difference of products.
private lemma from_endpoint {t p B E : ℝ} (hl : 1/5 ≤ t)
    (hp : 0 < p) (hu : p ≤ 7/10) (hm : 21 ≤ M t * p)
    (he : -96/5 ≤ E ∨ -16*(1+t) ≤ E)
    (hcert : 0 < -8*(1+t)*(M t)^2+21*M t*B+441*E) :
    0 < -8*(1+t)+p*B+p^2*E := by
  have ht : 0 < t := by linarith
  have hM : 0 < M t := by unfold M; positivity
  let z := 21 / M t
  have hz : 0 < z := by unfold z; positivity
  have hzp : z ≤ p := (div_le_iff₀ hM).mpr (by linarith)
  have ha : 0 < -8*(1+t)+z*B+z^2*E := by
    apply pos_of_mul_pos_left _ (sq_nonneg (M t))
    have hid : (-8*(1+t)+z*B+z^2*E)*(M t)^2 = -8*(1+t)*(M t)^2+21*M t*B+441*E := by
      unfold z
      field_simp
      ring
    exact hid.symm ▸ hcert
  have hzz : p*z ≤ 49/100 := by
    calc
      _ ≤ (7/10 : ℝ)*(7/10) := mul_le_mul hu (hzp.trans hu) hz.le (by norm_num)
      _ = _ := by norm_num
  have hb : 0 ≤ 8*(1+t) + E*(p*z) := by
    rcases he with he | he
    · linarith only [hl,hzz,mul_le_mul_of_nonneg_right he (mul_pos hp hz).le]
    · linarith only [mul_le_mul_of_nonneg_left hzz (show 0 ≤ 1+t by positivity),
        ht, mul_le_mul_of_nonneg_right he (mul_pos hp hz).le]
  apply pos_of_mul_pos_left _ hz.le
  linarith only [mul_pos ha hp, mul_nonneg (sub_nonneg.mpr hzp) hb]

private lemma quadratic_sign {u v k : ℝ} (hu : 0 < u) (hl : u/5 ≤ v) (hv : v ≤ u)
    (hp : u^2 ≤ 7/10) (hm : 21/25 ≤ u^2 + v^2 + 4*u*v/5)
    (hk : 0 ≤ k) (hk' : k ≤ 2*u/5) :
    0 < firstDeriv u v k ∧ 0 < firstDeriv v u (-k) := by
  let t := v/u
  let q := k/u
  have ht0 : 1/5 ≤ t := (le_div_iff₀ hu).mpr (by linarith)
  have ht1 : t ≤ 1 := (div_le_iff₀ hu).mpr (by linarith)
  have hq0 : 0 ≤ q := div_nonneg hk hu.le
  have hq1 : q ≤ 2/5 := (div_le_iff₀ hu).mpr (by linarith)
  have hu' : 0 < u^2 := by positivity
  have hmt : 21 ≤ M t * u^2 := by
    have he : M t * u^2 = 25*u^2 + 25*v^2 + 20*u*v := by
      unfold M t
      field_simp
      ring
    linarith
  obtain ⟨he1,he2⟩ := e_bounds ht0 ht1 hq0 hq1
  have hp1 := from_endpoint ht0 hu' hp hmt (.inl he1) (pu_pos t q ht0 ht1 hq0 hq1)
  have hp2 := from_endpoint ht0 hu' hp hmt (.inr he2) (pv_pos t q ht0 ht1 hq0 hq1)
  have hut : u*t = v := mul_div_cancel₀ _ hu.ne'
  have huq : u*q = k := mul_div_cancel₀ _ hu.ne'
  rw [← hut, ← huq, firstDeriv_u, firstDeriv_v]
  exact ⟨mul_pos hu (by linarith only [hp1]), mul_pos hu (by linarith only [hp2])⟩

private lemma swap (n : ℕ) (k u v : ℝ) :
    planeForce n k u v = planeForce n (-k) v u := by
  unfold planeForce
  dsimp only
  rw [mul_comm (rimRadius v) (rimRadius u), mul_comm v u]
  ring

private noncomputable def quadratic (u v k : ℝ) :=
  8*u^5*(u-k) + 8*v^5*(v+k) -
    2*(v*(u-k)+u*(v+k))*((1-u*v)^2+(1-u^2)*(1-v^2)) -
    4*(1-u*v)*(u*(1-v^2)*(u-k)+v*(1-u^2)*(v+k))

private lemma cancel_radii (u v k r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hr' : r^2 = 1-u^2) (hs' : s^2 = 1-v^2) :
    2*(u*(u-k)*(2*u^2)^2 + v*(v+k)*(2*v^2)^2 -
      (u*s+v*r)*((u-k)/r+(v+k)/s)*(1+r*s-u*v)^2/2 +
      (u*s-v*r)*((u-k)/r-(v+k)/s)*(1-r*s-u*v)^2/2) =
      quadratic u v k := by
  unfold quadratic
  rw [← hr', ← hs']
  field_simp
  ring

private lemma quadratic_deriv (u v k : ℝ) :
    HasDerivAt (fun x => quadratic x v k) (firstDeriv u v k) u := by
  have hd : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have hc (y : ℝ) := hasDerivAt_const u y
  have du := hd.sub_const k
  have dv := (hd.mul_const v).const_sub 1
  have dr := (hd.fun_pow 2).const_sub 1
  have hA := ((((hd.fun_pow 5).const_mul 8).fun_mul du).add_const (8*v^5*(v+k)))
  have hB := (((du.const_mul v).fun_add (hd.mul_const (v+k))).const_mul 2).fun_mul
    ((dv.fun_pow 2).fun_add (dr.mul_const (1-v^2)))
  have hC := (dv.const_mul 4).fun_mul
    (((hd.mul_const (1-v^2)).fun_mul du).fun_add ((dr.const_mul v).mul_const (v+k)))
  convert (hA.fun_sub hB).fun_sub hC using 1
  · rfl
  · unfold firstDeriv
    norm_num
    ring

private lemma deriv_two {u v : ℝ} (k : ℝ) (hu : u^2 < 1) (hv : v^2 < 1) :
    deriv (fun z => planeForce 2 k z v) u = firstDeriv u v k / 2 := by
  have he : (fun z => planeForce 2 k z v) =ᶠ[𝓝 u] (fun z => quadratic z v k / 2) := by
    have ht : ∀ᶠ z in 𝓝 u, z^2 < 1 :=
      ((continuous_id.pow 2 : Continuous (fun x : ℝ => x^2)).tendsto u).eventually_lt_const hu
    filter_upwards [ht] with z hz
    have h := cancel_radii z v k (rimRadius z) (rimRadius v)
      (Real.sqrt_pos.mpr (sub_pos.mpr hz)) (Real.sqrt_pos.mpr (sub_pos.mpr hv))
      (Real.sq_sqrt (sub_nonneg.mpr hz.le)) (Real.sq_sqrt (sub_nonneg.mpr hv.le))
    change 2*planeForce 2 k z v = quadratic z v k at h
    linarith
  exact he.deriv_eq.trans ((quadratic_deriv u v k).div_const 2).deriv

private noncomputable def upper (z y w d : ℝ) := 1+w*d-z*y
private noncomputable def lower (z y w d : ℝ) := 1-w*d-z*y
private noncomputable def sine (z y w d : ℝ) := z*d+y*w
private noncomputable def skew (z y w d : ℝ) := z*d-y*w
private noncomputable def speed (z y w d k : ℝ) := (z-k)/w + (y+k)/d
private noncomputable def delta (z y w d k : ℝ) := (z-k)/w - (y+k)/d
private noncomputable def factor (z w k : ℝ) := (1-k*z)/w^2

-- Product rule without dividing by the power base, which may vanish.
private lemma mixed_rule (n : ℕ) {S V H : ℝ → ℝ} {z w a b c m : ℝ}
    (hw : w ≠ 0) (hdS : HasDerivAt S (a/w) z) (hdV : HasDerivAt V (b/w) z)
    (hdH : HasDerivAt H (c/w) z) (hm : S z * c = H z * m) :
    HasDerivAt (fun x => S x * V x * H x ^ n)
      ((a*V z + S z*b + n*m*V z) * H z ^ n / w) z := by
  apply ((hdS.fun_mul hdV).fun_mul (hdH.fun_pow n)).congr_deriv
  cases n with
  | zero => simp; ring
  | succ n =>
    simp only [Nat.add_one_sub_one, Nat.cast_succ, pow_succ]
    field_simp
    linear_combination (n+1:ℝ) * V z * H z ^ n * hm

private lemma self_rule (n : ℕ) (z k : ℝ) :
    HasDerivAt (fun x => x*(x-k)*(2*x^2)^n)
      ((2*(n+1:ℝ)*z-(2*n+1)*k)*(2*z^2)^n) z := by
  have hd : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
  apply ((hd.fun_mul (hd.sub_const k)).fun_mul
    (((hd.fun_pow 2).const_mul 2).fun_pow n)).congr_deriv
  cases n with
  | zero => simp; ring
  | succ n =>
    simp only [Nat.add_one_sub_one, Nat.cast_succ, pow_succ]
    norm_num
    ring

private lemma radius_rule {z w : ℝ} (hz : z^2 < 1) (hr : w = rimRadius z) :
    HasDerivAt rimRadius (-z/w) z := by
  have hd : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
  apply ((((hd.fun_pow 2).const_sub 1).sqrt (sub_pos.mpr hz).ne')).congr_deriv
  rw [hr, rimRadius]
  norm_num
  ring

private lemma trig_identities {z y w d : ℝ} (hw : w^2 = 1-z^2) (hd : d^2 = 1-y^2) :
    (sine z y w d)^2 = upper z y w d * (1-(w*d-z*y)) ∧
    (skew z y w d)^2 = lower z y w d * (2-lower z y w d) := by
  unfold sine upper skew lower
  constructor <;> linear_combination (d^2+y^2)*hw + hd

private lemma derivatives {z y w d : ℝ} (hz : z^2 < 1) (hr : w = rimRadius z)
    (hw : 0 < w) (hw' : w^2 = 1-z^2) (k : ℝ) :
    HasDerivAt (fun x => sine x y (rimRadius x) d) ((w*d-z*y)/w) z ∧
    HasDerivAt (fun x => skew x y (rimRadius x) d) ((1-lower z y w d)/w) z ∧
    HasDerivAt (fun x => upper x y (rimRadius x) d) (-sine z y w d/w) z ∧
    HasDerivAt (fun x => lower x y (rimRadius x) d) (skew z y w d/w) z ∧
    HasDerivAt (fun x => speed x y (rimRadius x) d k) (factor z w k/w) z ∧
    HasDerivAt (fun x => delta x y (rimRadius x) d k) (factor z w k/w) z := by
  have ht : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
  have du := radius_rule hz hr
  have dv : HasDerivAt (fun x => (x-k)/rimRadius x) (factor z w k/w) z := by
    apply ((ht.sub_const k).fun_div du (hr ▸ hw.ne')).congr_deriv
    rw [← hr, factor]
    field_simp
    linarith
  refine ⟨?_, ?_, ?_, ?_, dv.add_const _, dv.sub_const _⟩
  · apply ((ht.mul_const d).fun_add (du.const_mul y)).congr_deriv
    field_simp
    ring
  · apply ((ht.mul_const d).fun_sub (du.const_mul y)).congr_deriv
    unfold lower
    field_simp
    ring
  · apply (((du.mul_const d).const_add 1).fun_sub (ht.mul_const y)).congr_deriv
    unfold sine
    field_simp
    ring
  · apply (((du.mul_const d).const_sub 1).fun_sub (ht.mul_const y)).congr_deriv
    unfold skew
    field_simp

private noncomputable def mainTerm (n : ℕ) (z w k : ℝ) :=
  2*w*(2*(n+1:ℝ)*z-(2*n+1)*k)*(2*z^2)^n

private noncomputable def score (n : ℕ) (z y w d k : ℝ) :=
  let h := w*d-z*y
  let S := sine z y w d
  let T := skew z y w d
  let V := speed z y w d k
  let U := delta z y w d k
  let Q := factor z w k
  let H := upper z y w d
  let L := lower z y w d
  mainTerm n z w k + (((n:ℝ)-(n+1)*h)*V-S*Q)*H^n +
    (((n:ℝ)+(n+1)*(1-L))*U+T*Q)*L^n

private lemma scaled_identity (n : ℕ) (k z y : ℝ) (hz : z^2 < 1) (hy : y^2 < 1) :
    2*rimRadius z*deriv (fun x => planeForce n k x y) z =
      score n z y (rimRadius z) (rimRadius y) k := by
  let w := rimRadius z
  let d := rimRadius y
  have hw : 0 < w := Real.sqrt_pos.mpr (sub_pos.mpr hz)
  have hw' : w^2 = 1-z^2 := Real.sq_sqrt (sub_nonneg.mpr hz.le)
  have hd' : d^2 = 1-y^2 := Real.sq_sqrt (sub_nonneg.mpr hy.le)
  obtain ⟨hS,hT,hH,hL,hV,hU⟩ := derivatives (y := y) (d := d) hz rfl hw hw' k
  obtain ⟨hs,ht⟩ := trig_identities hw' hd'
  have hs' : sine z y w d * -sine z y w d =
      upper z y w d * (-(1-(w*d-z*y))) := by rw [mul_neg, ← sq, hs, mul_neg]
  have ht' : skew z y w d * skew z y w d =
      lower z y w d * (2-lower z y w d) := by rw [← sq, ht]
  have dH := mixed_rule n hw.ne' hS hV hH hs'
  have dL := mixed_rule n hw.ne' hT hU hL ht'
  have htotal := (((self_rule n z k).add_const (y*(y+k)*(2*y^2)^n)).fun_sub
    (dH.div_const 2)).fun_add (dL.div_const 2)
  have he := htotal.deriv
  unfold planeForce
  dsimp only
  change 2*w*deriv (fun x => x*(x-k)*(2*x^2)^n+y*(y+k)*(2*y^2)^n -
    sine x y (rimRadius x) d * speed x y (rimRadius x) d k * upper x y (rimRadius x) d ^ n/2 +
    skew x y (rimRadius x) d * delta x y (rimRadius x) d k * lower x y (rimRadius x) d ^ n/2) z =
    score n z y w d k
  rw [he]
  unfold score mainTerm
  dsimp only [w] at *
  field_simp
  ring

private structure Box (u v k r s : ℝ) : Prop where
  hv : 0 < v
  hvu : v ≤ u
  hu : u^2 ≤ 7/10
  hk : 0 ≤ k
  hk' : k ≤ 2*u/5
  hr : 0 < r
  hs : 0 < s
  hr2 : r^2 = 1-u^2
  hs2 : s^2 = 1-v^2
  cap : r*s-u*v ≤ 2/5

private lemma Box.hu0 {u v k r s : ℝ} (b : Box u v k r s) : 0 < u := b.hv.trans_le b.hvu

private lemma Box.hv2 {u v k r s : ℝ} (b : Box u v k r s) : v^2 ≤ 7/10 :=
  (pow_le_pow_left₀ b.hv.le b.hvu 2).trans b.hu

private lemma Box.ellipse {u v k r s : ℝ} (b : Box u v k r s) :
    21/25 ≤ u^2+v^2+4*u*v/5 := by
  have hsq : (r*s)^2 ≤ (2/5+u*v)^2 :=
    pow_le_pow_left₀ (mul_pos b.hr b.hs).le (by linarith [b.cap]) 2
  rw [mul_pow, b.hr2, b.hs2] at hsq
  linarith

private lemma Box.usq {u v k r s : ℝ} (b : Box u v k r s) : 3/10 ≤ u^2 := by
  have h1 := pow_le_pow_left₀ b.hv.le b.hvu 2
  have h2 := mul_le_mul_of_nonneg_right b.hvu b.hu0.le
  linarith [b.ellipse]

private lemma Box.vlower {u v k r s : ℝ} (b : Box u v k r s) :
    u/5 ≤ v ∧ 7/250 ≤ v^2 := by
  let a := Real.sqrt (7/10)
  have ha : a^2 = 7/10 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 < a := by unfold a; positivity
  have hua : u ≤ a := by nlinarith [b.hu]
  have hva : a/5 ≤ v := by
    by_contra! h
    have hv := pow_lt_pow_left₀ h b.hv.le (by decide : 2 ≠ 0)
    have h2 := mul_le_mul hua h.le b.hv.le ha0.le
    linarith [b.ellipse,b.hu]
  exact ⟨by linarith, by linarith [pow_le_pow_left₀ (show 0 ≤ a/5 by positivity) hva 2]⟩

private lemma Box.radii {u v k r s : ℝ} (b : Box u v k r s) :
    3/10 ≤ r^2 ∧ r ≤ s ∧ s ≤ 1 ∧ (s-r)^2 ≤ 24/125 := by
  have hr : 3/10 ≤ r^2 := by linarith [b.hr2,b.hu]
  have hrs : r ≤ s := by
    nlinarith [b.hr, b.hs, b.hr2, b.hs2, pow_le_pow_left₀ b.hv.le b.hvu 2]
  have hs : s ≤ 1 := by nlinarith [b.hs2,sq_nonneg v]
  refine ⟨hr, hrs, hs, ?_⟩
  let a := Real.sqrt (3/10)
  have ha : a^2 = 3/10 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 < a := by unfold a; positivity
  have hr' : a ≤ r := by nlinarith [b.hr]
  have hs' : s ≤ 9*a/5 := by nlinarith [b.hs2,b.vlower.2]
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hrs) (show s-r ≤ 4*a/5 by linarith) 2
  linarith

private lemma Box.heights {u v k r s : ℝ} (b : Box u v k r s) :
    0 < upper u v r s ∧ 0 ≤ lower u v r s ∧ lower u v r s ≤ 1 ∧
    lower u v r s ≤ (8/35)*upper u v r s ∧ sine u v r s ≤ 1 := by
  obtain ⟨hr, hrs, _, hg⟩ := b.radii
  have h1 : 3/10 ≤ r*s := by linarith [mul_le_mul_of_nonneg_left hrs b.hr.le]
  have h2 : u*v ≤ 7/10 := by linarith [b.hu, mul_le_mul_of_nonneg_left b.hvu b.hu0.le]
  have hlo : -2/5 ≤ r*s-u*v := by linarith
  have hhi := b.cap
  have h0 : 0 < upper u v r s := by unfold upper; linarith
  have hL0 : 0 ≤ lower u v r s := by
    unfold lower
    linarith [sq_nonneg (s-r), sq_nonneg (u-v), b.hr2, b.hs2]
  have hL1 : lower u v r s ≤ 1 := by unfold lower; linarith [mul_pos b.hu0 b.hv]
  obtain ⟨he,_⟩ := trig_identities b.hr2 b.hs2
  have hS : (sine u v r s)^2 = 1-(r*s-u*v)^2 := by rw [he]; unfold upper; ring
  have hS' : 21/25 ≤ (sine u v r s)^2 := by
    nlinarith only [hS, mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
  have hid : lower u v r s * (1-(r*s-u*v)) = (s-r)^2 := by
    unfold lower
    linear_combination (s^2-1)*b.hr2 - u^2*b.hs2
  have heq : lower u v r s * (sine u v r s)^2 = upper u v r s * (s-r)^2 := by
    rw [he, ← hid]
    ring
  refine ⟨h0,hL0,hL1,?_,by nlinarith [sq_nonneg (r*s-u*v)]⟩
  linarith only [heq,mul_le_mul_of_nonneg_left hS' hL0,
    mul_le_mul_of_nonneg_left hg h0.le]

private lemma tail_gain {n : ℕ} (hn : 3 ≤ n) :
    (2*n+3:ℝ)*(8/35:ℝ)^n ≤ 27/250 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : (2*((n:ℝ)+1)+3)*(8/35) ≤ 2*n+3 := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
    linarith only [ih, mul_le_mul_of_nonneg_right h (show 0 ≤ (8/35:ℝ)^n by positivity)]

private lemma score_lower {n : ℕ} (hn : 3 ≤ n) {V U Q H L S T A C h : ℝ}
    (hV : 0 < V) (hU : -V ≤ U) (hQ : 0 ≤ Q) (hH : 0 < H)
    (hL : 0 ≤ L) (hl : L ≤ 1) (hrel : L ≤ (8/35)*H)
    (hT : -S ≤ T) (hC : S*Q ≤ C*V) (hc : C ≤ 2) (hh : h ≤ 2/5) :
    A + ((3*n-2:ℝ)/5-C-27/250)*V*H^n ≤
    A + (((n:ℝ)-(n+1)*h)*V-S*Q)*H^n +
      (((n:ℝ)+(n+1)*(1-L))*U+T*Q)*L^n := by
  have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hs : ((3*n-2:ℝ)/5-C)*V ≤ ((n:ℝ)-(n+1)*h)*V-S*Q := by
    have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_right ha hV.le,hC]
  have hb : -(2*n+3:ℝ)*V ≤ ((n:ℝ)+(n+1)*(1-L))*U+T*Q := by
    have hD : 0 ≤ (n:ℝ)+(n+1)*(1-L) :=
      add_nonneg hp (mul_nonneg (by positivity) (sub_nonneg.mpr hl))
    have ht := mul_le_mul_of_nonneg_right hT hQ
    have hm := mul_le_mul_of_nonneg_right hc hV.le
    have hf := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) hL) hV.le
    linarith only [mul_le_mul_of_nonneg_left hU hD, ht, hC, hm, hf]
  have hr : (2*n+3:ℝ)*L^n ≤ (27/250)*H^n := by
    calc
      _ ≤ (2*n+3:ℝ)*((8/35)*H)^n := by gcongr
      _ = ((2*n+3:ℝ)*(8/35:ℝ)^n)*H^n := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (tail_gain hn) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg hH.le n),
    mul_le_mul_of_nonneg_right hb (pow_nonneg hL n), mul_le_mul_of_nonneg_left hr hV.le]

private lemma gain {n : ℕ} (hn : 3 ≤ n) {z y w d k C : ℝ}
    (hV : 0 < speed z y w d k) (hU : -speed z y w d k ≤ delta z y w d k)
    (hQ : 0 ≤ factor z w k) (hH : 0 < upper z y w d)
    (hL : 0 ≤ lower z y w d) (hl : lower z y w d ≤ 1)
    (hrel : lower z y w d ≤ (8/35)*upper z y w d)
    (hT : -sine z y w d ≤ skew z y w d)
    (hC : sine z y w d * factor z w k ≤ C*speed z y w d k)
    (hc : C ≤ 2) (hh : w*d-z*y ≤ 2/5) :
    mainTerm n z w k + ((3*n-2:ℝ)/5-C-27/250)*speed z y w d k*(upper z y w d)^n ≤
      score n z y w d k :=
  score_lower hn hV hU hQ hH hL hl hrel hT hC hc hh

private lemma Box.speed_pos {u v k r s : ℝ} (b : Box u v k r s) :
    0 < speed u v r s k := by
  exact add_pos (div_pos (by linarith [b.hk', b.hu0]) b.hr)
    (div_pos (add_pos_of_pos_of_nonneg b.hv b.hk) b.hs)

private lemma Box.scale {u v k r s : ℝ} (b : Box u v k r s) :
    speed u v r s k * r * s = sine u v r s - k*(s-r) := by
  have hr := b.hr
  have hs := b.hs
  unfold speed sine
  field_simp
  ring

private lemma Box.Qpos {u v k r s : ℝ} (b : Box u v k r s) : 0 ≤ factor u r k := by
  exact div_nonneg (by linarith [mul_le_mul_of_nonneg_right b.hk' b.hu0.le, b.hu])
    (sq_nonneg _)

private lemma Box.ratio_u {u v k r s : ℝ} (b : Box u v k r s) :
    sine u v r s * factor u r k ≤ (1/r)*speed u v r s k := by
  have haux : s-r ≤ u*sine u v r s := by
    unfold sine
    have h := mul_nonneg b.hr.le (show 0 ≤ 1+u*v-r*s by
      linarith [b.cap])
    linarith only [h, congrArg (fun x : ℝ => x*s) b.hr2]
  have hc : sine u v r s * (1-k*u) ≤ speed u v r s k * r := by
    calc
      _ ≤ speed u v r s k * r * s := by
        rw [b.scale]
        linarith only [mul_le_mul_of_nonneg_left haux b.hk]
      _ ≤ _ := mul_le_of_le_one_right (mul_pos b.speed_pos b.hr).le b.radii.2.2.1
  have hr := b.hr
  unfold factor
  field_simp
  linarith only [hc]

private lemma Box.ratio_v {u v k r s : ℝ} (b : Box u v k r s) :
    sine v u s r * factor v s (-k) ≤ (32/25)*speed v u s r (-k) := by
  have h0 : k*s ≤ sine u v r s := by
    unfold sine
    linarith only [mul_le_mul_of_nonneg_right (show k ≤ u by linarith [b.hk',b.hu0]) b.hs.le,
      mul_pos b.hv b.hr]
  have h1 : sine u v r s ≤ speed u v r s k*s^2 := by
    apply le_of_mul_le_mul_right _ b.hr
    linarith only [mul_nonneg (sub_nonneg.mpr b.radii.2.1) (sub_nonneg.mpr h0),
      congrArg (fun z => z*s) b.scale]
  have h2 : 1+k*v ≤ 32/25 := by
    have he : u*v ≤ 7/10 := by linarith [b.hu, mul_le_mul_of_nonneg_left b.hvu b.hu0.le]
    linarith only [he, mul_le_mul_of_nonneg_right b.hk' b.hv.le]
  have h3 : sine v u s r * (1-(-k)*v) ≤ (32/25)*speed v u s r (-k)*s^2 := by
    have hs : sine v u s r = sine u v r s := by unfold sine; ring
    have hv : speed v u s r (-k) = speed u v r s k := by unfold speed; ring
    rw [hs,hv]
    linarith only [mul_le_mul_of_nonneg_right h1
      (show 0 ≤ 1+k*v from add_nonneg zero_le_one (mul_nonneg b.hk b.hv.le)),
      mul_le_mul_of_nonneg_left h2 (mul_pos b.speed_pos (sq_pos_of_pos b.hs)).le]
  unfold factor
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (sq_pos_of_pos b.hs)).mpr h3

private lemma Box.reciprocal {u v k r s : ℝ} (b : Box u v k r s) :
    1/r ≤ 183/100 ∧ 1/r ≤ 1+(6/5)*u^2 := by
  have h0 : 547/1000 ≤ r := by nlinarith [b.hr,b.radii.1]
  have he : 1 ≤ 6/5*r*(r+1) := by linarith [b.radii.1]
  constructor
  · exact (div_le_iff₀ b.hr).mpr (by linarith)
  · apply (div_le_iff₀ b.hr).mpr
    apply le_of_mul_le_mul_right _ (show 0 < r+1 by linarith)
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg u), b.hr2]

private lemma Box.cubic_gain {u v k r s : ℝ} (b : Box u v k r s) :
    (14/5)*u^4 * speed u v r s k * upper u v r s ^ 3 ≤ mainTerm 3 u r k := by
  obtain ⟨hr, hrs, _, _⟩ := b.radii
  obtain ⟨hH, _, _, _, hS⟩ := b.heights
  have hspeed : speed u v r s k*r^2 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hrs (mul_pos b.speed_pos b.hr).le
    linarith only [h1, b.scale, hS, mul_nonneg b.hk (sub_nonneg.mpr hrs)]
  have hp : 91/200 ≤ r*u := by
    have ht : 21/100 ≤ (r*u)^2 := by
      rw [mul_pow, b.hr2]
      linarith only [mul_nonneg (sub_nonneg.mpr b.usq) (sub_nonneg.mpr b.hu)]
    nlinarith only [ht, mul_pos b.hr b.hu0]
  have hB : (14/5)*(7/5:ℝ)^3 ≤ (52/5)*(r*u)^3*8 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hp 3]
  have hA : 26*u/5 ≤ 8*u-7*k := by linarith [b.hk']
  have hH3 := pow_le_pow_left₀ hH.le
    (show upper u v r s ≤ 7/5 by unfold upper; linarith [b.cap]) 3
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos b.hr)
  calc
    _ = (14/5)*u^4 * (speed u v r s k*r^2) * upper u v r s ^ 3 := by ring
    _ ≤ (14/5)*u^4 * 1 * (7/5:ℝ)^3 := by
      have := b.speed_pos
      gcongr
    _ ≤ (52/5)*(r*u)^3*8*u^4 := by
      linarith only [mul_le_mul_of_nonneg_right hB (show 0 ≤ u^4 by positivity)]
    _ ≤ mainTerm 3 u r k * r^2 := by
      unfold mainTerm
      norm_num
      linarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ 16*r^3*u^6 by
        have := b.hr; positivity)]

private lemma main_pos (n : ℕ) {z w k : ℝ} (hw : 0 < w) (hz : 0 < z) (hk : k < z) :
    0 < mainTerm n z w k := by
  have h : 0 < 2*(n+1:ℝ)*z-(2*n+1)*k := by
    linarith only [hz, mul_pos (show 0 < 2*(n:ℝ)+1 by positivity) (sub_pos.mpr hk)]
  unfold mainTerm
  positivity

private lemma Box.positive_u {u v k r s : ℝ} (b : Box u v k r s)
    {n : ℕ} (hn : 3 ≤ n) : 0 < score n u v r s k := by
  obtain ⟨hH,hL,hl,hrel,_⟩ := b.heights
  have hT : -sine u v r s ≤ skew u v r s := by
    unfold sine skew
    linarith [mul_pos b.hu0 b.hs]
  have hU : -speed u v r s k ≤ delta u v r s k := by
    unfold speed delta
    linarith [div_pos (show 0 < u-k by linarith [b.hk', b.hu0]) b.hr]
  have he (C : ℝ) (hC : 1/r ≤ C) (hc : C ≤ 2) :=
    gain hn b.speed_pos hU b.Qpos hH hL hl hrel hT
      (b.ratio_u.trans (mul_le_mul_of_nonneg_right hC b.speed_pos.le)) hc b.cap
  have hV := b.speed_pos
  rcases hn.eq_or_lt with h | h
  · subst n
    have hsmall := he (1+(6/5)*u^2) b.reciprocal.2 (by linarith [b.hu])
    have hcoeff : 0 < 14/5*u^4 + ((3*3-2:ℝ)/5-(1+6/5*u^2)-27/250) := by
      linarith only [sq_nonneg (14*u^2-3)]
    have hpos := mul_pos (mul_pos hcoeff hV) (pow_pos hH 3)
    norm_num only [Nat.cast_ofNat] at hsmall
    linarith only [hsmall,hpos,b.cubic_gain]
  · have h4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    have ha : 0 < (3*n-2:ℝ)/5-183/100-27/250 := by linarith
    have hm := main_pos n b.hr b.hu0 (show k < u by linarith [b.hk', b.hu0])
    exact (add_pos hm (mul_pos (mul_pos ha hV) (pow_pos hH n))).trans_le
      (he _ b.reciprocal.1 (by norm_num))

private lemma Box.positive_v {u v k r s : ℝ} (b : Box u v k r s)
    {n : ℕ} (hn : 3 ≤ n) : 0 < score n v u s r (-k) := by
  have hV : 0 < speed v u s r (-k) := by
    rw [show speed v u s r (-k) = speed u v r s k by unfold speed; ring]
    exact b.speed_pos
  have hU : -speed v u s r (-k) ≤ delta v u s r (-k) := by
    unfold speed delta
    linarith [div_pos (show 0 < v-(-k) by linarith [b.hk,b.hv]) b.hs]
  have hQ : 0 ≤ factor v s (-k) :=
    div_nonneg (by linarith [mul_nonneg b.hk b.hv.le]) (sq_nonneg s)
  have hT : -sine v u s r ≤ skew v u s r := by
    unfold sine skew
    linarith [mul_pos b.hv b.hr]
  have hh : s*r-v*u ≤ 2/5 := by linarith [b.cap]
  obtain ⟨hH,hL,hl,hrel,_⟩ := b.heights
  rw [show upper u v r s = upper v u s r by unfold upper; ring] at hH hrel
  rw [show lower u v r s = lower v u s r by unfold lower; ring] at hL hl hrel
  have he := gain hn hV hU hQ hH hL hl hrel hT b.ratio_v (by norm_num) hh
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < (3*n-2:ℝ)/5-32/25-27/250 := by linarith
  have hm := main_pos n b.hs b.hv (show -k < v by linarith [b.hk,b.hv])
  exact (add_pos hm (mul_pos (mul_pos ha hV) (pow_pos hH n))).trans_le he

end M705Work
open M705Work

theorem verifiedM705 : M705 := by
  intro n k u v hn hv hvu hu hcap hk hk'
  have hu2 : u^2 ≤ 7/10 := by
    have h := pow_le_pow_left₀ (hv.trans_le hvu).le hu 2
    rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7/10)] at h
  have hv2 : v^2 ≤ 7/10 := (pow_le_pow_left₀ hv.le hvu 2).trans hu2
  have hur : u^2 < 1 := by linarith
  have hvr : v^2 < 1 := by linarith
  have box : Box u v k (rimRadius u) (rimRadius v) :=
    ⟨hv,hvu,hu2,hk,hk', Real.sqrt_pos.mpr (sub_pos.mpr hur),
      Real.sqrt_pos.mpr (sub_pos.mpr hvr), Real.sq_sqrt (sub_nonneg.mpr hur.le),
      Real.sq_sqrt (sub_nonneg.mpr hvr.le),hcap⟩
  rw [show (fun x => planeForce n k u x) = (fun x => planeForce n (-k) x u) from
    funext (swap n k u)]
  rcases hn.eq_or_lt with h | h
  · subst n
    obtain ⟨du,dv⟩ := quadratic_sign box.hu0 box.vlower.1 hvu hu2 box.ellipse hk hk'
    rw [deriv_two k hur hvr, deriv_two (-k) hvr hur]
    exact ⟨by positivity, by positivity⟩
  · have hu' := box.positive_u h
    have hv' := box.positive_v h
    rw [← scaled_identity n k u v hur hvr] at hu'
    rw [← scaled_identity n (-k) v u hvr hur] at hv'
    exact ⟨pos_of_mul_pos_right hu' (mul_pos (by norm_num) box.hr).le,
      pos_of_mul_pos_right hv' (mul_pos (by norm_num) box.hs).le⟩

end Sphere.Proofs
