import SphereTasks.Part3
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push








/-! On the eight conic nodes, the cubic tensor moments yield barycentric
weights. The second tensor moments determine a logarithmic derivative modulo
the quartic Q. A double-root count upgrades the two congruences to a
polynomial identity, whose two lowest even coefficients give the result. -/
noncomputable section
open scoped RealInnerProductSpace ComplexConjugate
open Polynomial

namespace Sphere.Proofs
open Sphere.Tasks

namespace M329Aux

abbrev J := Fin 8
abbrev Vec8 := J → ℂ
abbrev P8 := Points 8

def height (Y : P8) (i : J) : ℂ := Y i 2
def weight (Y : P8) (z : Vec8) (i : J) := height Y i ^ 3 / z i ^ 3

variable {Y : P8} {a b : ℝ} {z : Vec8}


def rootPoly (z : Vec8) (s : Finset J) : ℂ[X] := ∏ i ∈ s,(X - C (z i))
def P (z : Vec8) := rootPoly z Finset.univ
def D (z : Vec8) (i : J) := rootPoly z (Finset.univ.erase i)

lemma root_degree (z : Vec8) (s : Finset J) : (rootPoly z s).natDegree = s.card := by
  rw [rootPoly,natDegree_prod s _ (fun i _ => X_sub_C_ne_zero (z i))]
  simp

lemma root_eval (z : Vec8) (s : Finset J) (t : ℂ) :
    (rootPoly z s).eval t = ∏ i ∈ s,(t - z i) := by
  simp only [rootPoly,eval_prod,eval_sub,eval_X,eval_C]

lemma root_zero (z : Vec8) {s : Finset J} {i : J} (hi : i ∈ s) :
    (rootPoly z s).eval (z i) = 0 := by
  rw [root_eval]
  exact Finset.prod_eq_zero hi (sub_self _)

lemma nd_ne (h : Function.Injective z) (i : J) : nodeDeriv z i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr (h.ne (Finset.mem_erase.mp hj).1.symm)


def beta (a b : ℝ) : ℂ := ((a:ℂ)^2 - (b:ℂ)^2)/4
def gamma (a b : ℝ) : ℂ := 1 + ((a:ℂ)^2 + (b:ℂ)^2)/2
def moment (a b : ℝ) : ℂ := 8/3 * (1/(a:ℂ)^2 - 1/(b:ℂ)^2)

def Q (u v : ℂ) : ℂ[X] := C u * X^4 + C v * X^2 + C u


structure Moments (z : Vec8) (q : ℂ[X]) (m : ℂ) : Prop where
  s0 : ∑ i,1/q.eval (z i) = m
  s1 : ∑ i,z i/q.eval (z i) = 0
  s2 : ∑ i,z i^2/q.eval (z i) = 8/3
  s3 : ∑ i,z i^3/q.eval (z i) = 0


lemma coeff_P (z : Vec8) {k : ℕ} (hk : k ≤ 8) :
    (P z).coeff k = nodeCoeff z k := by
  have he : P z = ∑ s ∈ (Finset.univ : Finset J).powerset,
      C ((-1:ℂ)^s.card * ∏ i ∈ s,z i) * X^((Finset.univ \ s).card) := by
    have hh (i : J) : X - C (z i) = C ((-1:ℂ)*z i) + X := by simp; ring
    simp only [P,rootPoly,hh,Finset.prod_add,← map_prod,Finset.prod_const,
      Finset.prod_mul_distrib]
  rw [he,finsetSum_coeff,nodeCoeff,Finset.powersetCard_eq_filter,
    Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hn := Finset.mem_powerset.mp hs
  have hl := Finset.card_le_card hn
  rw [coeff_C_mul_X_pow,Finset.card_sdiff_of_subset hn]
  simp only [Finset.card_univ,J,Fintype.card_fin] at hl ⊢
  by_cases h : s.card = 8 - k
  · rw [h,ite_eq_left (by omega),ite_eq_left rfl]
  · rw [ite_eq_right (by omega),ite_eq_right h,mul_zero]

lemma degree_P (z : Vec8) : (P z).natDegree = 8 := by
  simp [P,root_degree,J]

lemma P_zero (z : Vec8) (i : J) : (P z).eval (z i) = 0 :=
  root_zero z (Finset.mem_univ _)

lemma P_fact (z : Vec8) (i : J) : P z = D z i * (X - C (z i)) :=
  (Finset.prod_erase_mul Finset.univ (fun j => X - C (z j)) (Finset.mem_univ i)).symm

lemma P_deriv (z : Vec8) : derivative (P z) = ∑ i,D z i := by
  simp [P,D,rootPoly,derivative_prod_finset]

lemma P_deriv_at (z : Vec8) (i : J) :
    (derivative (P z)).eval (z i) = nodeDeriv z i := by
  rw [P_fact z i,derivative_mul]
  simp [D,root_eval,nodeDeriv]

-- The logarithmic derivative modulo Q via quartic divided differences.
def S (u v m : ℂ) : ℂ[X] :=
  -(C u * (C m*X^3 + C (8/3:ℂ)*X) + C v * (C m*X))

def T (u v : ℂ) : ℂ[X] := 48*C u*X^2 - 8*(C v - 3)

def divDiff (u v : ℂ) (t : ℂ) : ℂ[X] :=
  let q := (Q u v).eval t
  C u * (C (1/q)*X^3 + C (t/q)*X^2 + C (t^2/q)*X + C (t^3/q)) +
    C v * (C (1/q)*X + C (t/q))

lemma one_diff (u v t : ℂ) (ht : (Q u v).eval t ≠ 0) :
    1 + divDiff u v t * (X - C t) = C (((Q u v).eval t)⁻¹) * Q u v := by
  have hh := congrArg (C : ℂ →+* ℂ[X]) (inv_mul_cancel₀ ht)
  simp only [Q,eval_add,eval_mul,eval_C,eval_pow,eval_X,map_one,map_mul,map_add,map_pow] at hh
  simp only [divDiff,Q,eval_add,eval_mul,eval_C,eval_pow,eval_X,div_eq_mul_inv,
    map_one,map_mul,map_pow]
  linear_combination -hh

lemma sum_diff (z : Vec8) (u v m : ℂ) (h : Moments z (Q u v) m) :
    (∑ i,divDiff u v (z i)) = -S u v m := by
  simp only [divDiff,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← map_sum,
    h.s0,h.s1,h.s2,h.s3,map_zero,zero_mul,add_zero,S,neg_neg]

lemma congruence (z : Vec8) (u v m : ℂ) (h : Moments z (Q u v) m)
    (hn : ∀ i,(Q u v).eval (z i) ≠ 0) :
    Q u v ∣ derivative (P z) - S u v m * P z := by
  have hi (i : J) : Q u v ∣ D z i + divDiff u v (z i)*P z := by
    refine ⟨D z i*C (((Q u v).eval (z i))⁻¹),?_⟩
    rw [P_fact z i]
    linear_combination D z i * one_diff u v (z i) (hn i)
  have hh := Finset.dvd_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_diff _ _ _ _ h,neg_mul,
    ← P_deriv,← sub_eq_add_neg] at hh
  exact hh

lemma constants (h : conic8 Y a b z) :
    beta a b ≠ 0 ∧ 4*beta a b^2 = (gamma a b-1)*(gamma a b-3) ∧
    3*beta a b*moment a b = -4*(gamma a b-3) := by
  have ha : (a:ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hb : (b:ℂ) ≠ 0 := by exact_mod_cast h.2.1.ne'
  have hab : (a:ℂ)^2 + (b:ℂ)^2 = (a:ℂ)^2 * b^2 := by
    have hq : 1/(a:ℂ)^2 + 1/(b:ℂ)^2 = 1 := by exact_mod_cast h.2.2.2.1
    field_simp at hq
    linear_combination hq
  unfold beta gamma moment
  refine ⟨div_ne_zero (sub_ne_zero.mpr ?_) (by norm_num),?_,?_⟩
  · have he : a^2 ≠ b^2 := by
      intro hh
      apply h.2.2.1
      nlinarith [h.1,h.2.1]
    exact_mod_cast he
  · linear_combination hab
  · field_simp
    linear_combination -16 * ((a:ℂ)^2 + (b:ℂ)^2) * hab

lemma T_congruence {u v m : ℂ} (ha : 4*u^2 = (v-1)*(v-3)) (hb : 3*u*m = -4*(v-3)) :
    Q u v ∣ 3*derivative (Q u v)*S u v m - T u v := by
  refine ⟨-12*C u*C m*X^2 - (32*C u + 6*C v*C m),?_⟩
  have h1 := congrArg (C : ℂ →+* ℂ[X]) ha
  have h2 := congrArg (C : ℂ →+* ℂ[X]) hb
  simp only [map_mul,map_sub,map_neg,map_one,map_ofNat,map_pow] at h1 h2
  have hk : 3*C (8/3:ℂ) = (8:ℂ[X]) := by
    rw [← map_ofNat C 3,← map_mul]
    norm_num
    exact map_ofNat C 8
  simp only [Q,S,T,map_add,derivative_mul,derivative_C,derivative_X,derivative_pow,
    zero_mul,add_zero,zero_add]
  norm_num
  simp only [map_ofNat]
  linear_combination 8*h1 + (4*C u*X^2 + 2*C v)*h2 -
    (4*C u^2*X^4 + 2*C u*C v*X^2)*hk

def difference (p q t : ℂ[X]) (k : ℂ) : ℂ[X] :=
  q*((derivative p)^2 - 2*p*derivative (derivative p)) +
  3*derivative q*p*derivative p - t*p^2 - C k*q^4

lemma diff_dvd {p q s t : ℂ[X]} (k : ℂ)
    (hp : q ∣ derivative p - s*p) (ht : q ∣ 3*derivative q*s - t) :
    q ∣ difference p q t k := by
  obtain ⟨r,hr⟩ := hp
  obtain ⟨b,hb⟩ := ht
  refine ⟨(derivative p)^2 - 2*p*derivative (derivative p) +
    3*derivative q*p*r + p^2*b - C k*q^3,?_⟩
  unfold difference
  linear_combination 3*derivative q*p*hr + p^2*hb

lemma diff_roots (p q t : ℂ[X]) (k x : ℂ)
    (hx : p.eval x = 0) (he : ((derivative p).eval x)^2 = k*(q.eval x)^3) :
    (difference p q t k).eval x = 0 ∧ (derivative (difference p q t k)).eval x = 0 := by
  constructor
  · simp only [difference,eval_add,eval_sub,eval_mul,eval_C,eval_pow,hx]
    linear_combination q.eval x * he
  · simp only [difference,map_add,map_sub,derivative_pow,derivative_mul,derivative_C,
      eval_add,eval_sub,eval_mul,eval_C,eval_pow,hx]
    norm_num
    linear_combination 4*(derivative q).eval x * he

lemma deg_Q {u : ℂ} (v : ℂ) (hu : u ≠ 0) : (Q u v).natDegree = 4 := by
  have hu4 : (C u*X^4).natDegree = 4 := by rw [natDegree_C_mul hu,natDegree_X_pow]
  have hv : (C v*X^2).natDegree ≤ 2 := by
    exact natDegree_mul_le.trans (by simp)
  have hh : (C u*X^4+C v*X^2).natDegree = 4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega : (C v*X^2).natDegree < (C u*X^4).natDegree),hu4]
  rw [Q,natDegree_add_eq_left_of_natDegree_lt,hh]
  simp [hh]

lemma deg_T (u v : ℂ) : (T u v).natDegree ≤ 2 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have ha := natDegree_mul_le (p := (48:ℂ[X])) (q := C u)
    norm_num at ha ⊢
    omega
  · have ha := natDegree_sub_le (C v) (3:ℂ[X])
    refine natDegree_mul_le.trans ?_
    norm_num at ha ⊢
    omega

lemma deg_diff {p q t : ℂ[X]} (k : ℂ)
    (hp : p.natDegree = 8) (hq : q.natDegree = 4) (ht : t.natDegree ≤ 2) :
    (difference p q t k).natDegree ≤ 18 := by
  have hp1 := natDegree_derivative_le p
  have hp2 := natDegree_derivative_le (derivative p)
  have hq1 := natDegree_derivative_le q
  unfold difference
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · have ha := natDegree_pow_le (p := derivative p) (n := 2)
    have hb := natDegree_mul_le (p := (2:ℂ[X])) (q := p)
    have hc := natDegree_mul_le (p := 2*p) (q := derivative (derivative p))
    have hd := natDegree_sub_le (p := (derivative p)^2) (q := 2*p*derivative (derivative p))
    refine natDegree_mul_le.trans ?_
    norm_num at hb
    omega
  · have ha := natDegree_mul_le (p := (3:ℂ[X])) (q := derivative q)
    have hb := natDegree_mul_le (p := 3*derivative q) (q := p)
    refine natDegree_mul_le.trans ?_
    norm_num at ha
    omega
  · have ha := natDegree_pow_le (p := p) (n := 2)
    exact natDegree_mul_le.trans (by omega)
  · have ha := natDegree_pow_le (p := q) (n := 4)
    exact natDegree_mul_le.trans (by rw [natDegree_C]; omega)

def ode (p q t : ℂ[X]) : ℂ[X] :=
  2*q^2*derivative (derivative (derivative p))
  - 9*q*derivative q*derivative (derivative p)
  + (2*t*q - 3*q*derivative (derivative q) + 12*(derivative q)^2)*derivative p
  + (derivative t*q - 4*t*derivative q)*p

lemma annihilate (p q t : ℂ[X]) (k : ℂ) (hp : p ≠ 0) (he : difference p q t k = 0) :
    ode p q t = 0 := by
  have hh : q*derivative (difference p q t k) - 4*derivative q*difference p q t k =
      -p*ode p q t := by
    simp only [difference,ode,map_sub,map_add,derivative_mul,derivative_pow,
      derivative_C,derivative_ofNat]
    norm_num
    simp only [map_ofNat]
    ring
  rw [he,map_zero,mul_zero,mul_zero,sub_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (neg_ne_zero.mpr hp)


lemma rows (p : ℂ[X]) (u v : ℂ) (he : ode p (Q u v) (T u v) = 0) :
    12*u^2*p.coeff 3 = 2*u*(11*v-24)*p.coeff 1 ∧
    120*u^2*p.coeff 5 = 6*u*(25*v-24)*p.coeff 3 -
      (156*u^2 + 90*v^2 - 144*v)*p.coeff 1 := by
  have h0 := congrArg (fun f : ℂ[X] => f.coeff 0) he
  have h2 := congrArg (fun f : ℂ[X] => f.coeff 2) he
  have ad₁ : Finset.antidiagonal 1 = {(0,1),(1,0)} := by decide
  have ad₂ : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  norm_num [ode,Q,T,sq,coeff_derivative,coeff_mul,ad₁,ad₂,coeff_C,
    coeff_X_pow,coeff_X] at h0 h2
  constructor
  · linear_combination h0
  · linear_combination h2

lemma final_coeff {p : ℂ[X]} {u v : ℂ} (hu : u ≠ 0) (ha : 4*u^2 = (v-1)*(v-3))
    (he : ode p (Q u v) (T u v) = 0) :
    120*u^2*p.coeff 3 = 20*u*(11*v-24)*p.coeff 1 ∧
    120*u^2*p.coeff 5 = (146*v^2-564*v+459)*p.coeff 1 := by
  obtain ⟨h0,h2⟩ := rows p u v he
  constructor
  · linear_combination 10*h0
  · have hh : 6*u*p.coeff 3 = (11*v-24)*p.coeff 1 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hu)
      linear_combination h0
    linear_combination h2 + (25*v-24)*hh - 39*p.coeff 1*ha


def lin (Y : P8) (c : Fin 3 → ℂ) (i : J) : ℂ := ∑ k,c k * (Y i k : ℂ)
def up (a b : ℝ) : Fin 3 → ℂ := ![(a:ℂ)⁻¹, Complex.I*(b:ℂ)⁻¹,0]
def dn (a b : ℝ) : Fin 3 → ℂ := ![(a:ℂ)⁻¹,-Complex.I*(b:ℂ)⁻¹,0]
def mid : Fin 3 → ℂ := ![0,0,1]

lemma sum_cubics (hd : Design3 Y) (f g h : Fin 3 → ℂ) :
    ∑ i,lin Y f i * lin Y g i * lin Y h i = 0 := by
  have expn (i : J) : lin Y f i * lin Y g i * lin Y h i =
      ∑ a,∑ b,∑ c, (f c*g b*h a)*((Y i a:ℂ)*Y i b*Y i c) := by
    simp only [lin,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  simp_rw [expn]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  have ht : ∑ i, ((Y i a:ℂ) * Y i b * Y i c) = 0 := by exact_mod_cast hd.2 a b c
  rw [← Finset.mul_sum,ht,mul_zero]

lemma coordinates (h : conic8 Y a b z) (i : J) :
    lin Y (up a b) i = height Y i * z i ∧
    lin Y (dn a b) i = height Y i / z i ∧ lin Y mid i = height Y i := by
  obtain ⟨hn,_,hx,hy⟩ := h.2.2.2.2.2 i
  have ha : (a:ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hb : (b:ℂ) ≠ 0 := by exact_mod_cast h.2.1.ne'
  have hz : z i ≠ 0 := by intro he; simp [he] at hn
  have hsq : (z i).re^2+(z i).im^2 = 1 := by
    have hs := Complex.sq_norm (z i)
    rw [hn] at hs
    simpa [Complex.normSq_apply,pow_two] using hs.symm
  have hsq' : ((z i).re:ℂ)^2+((z i).im:ℂ)^2=1 := by exact_mod_cast hsq
  have hxi : (Y i 0:ℂ) = (a:ℂ) * (z i).re * (Y i 2:ℂ) := by exact_mod_cast hx
  have hyi : (Y i 1:ℂ) = (b:ℂ) * (z i).im * (Y i 2:ℂ) := by exact_mod_cast hy
  have hzd := Complex.re_add_im (z i)
  have hpos : lin Y (up a b) i = height Y i *((z i).re+(z i).im*Complex.I) := by
    simp [-Complex.re_add_im,lin,up,height,Fin.sum_univ_succ,hxi,hyi] <;> field_simp [ha,hb] <;> ring
  have hneg : lin Y (dn a b) i = height Y i *((z i).re-(z i).im*Complex.I) := by
    simp [lin,dn,height,Fin.sum_univ_succ,hxi,hyi] <;> field_simp [ha,hb] <;> ring
  refine ⟨hpos.trans (by rw [hzd]),?_,by simp [lin,mid,height,Fin.sum_univ_succ]⟩
  apply (eq_div_iff hz).mpr
  rw [hneg]
  calc
    _ = height Y i * ((((z i).re:ℂ) - (z i).im*Complex.I) *
          (((z i).re:ℂ) + (z i).im*Complex.I)) := by rw [hzd,mul_assoc]
    _ = height Y i := by
      linear_combination height Y i * hsq' - height Y i*((z i).im:ℂ)^2*Complex.I_sq

lemma power_moments (hd : Design3 Y) (h : conic8 Y a b z) (k : ℕ) (hk : k ≤ 6) :
    ∑ i,weight Y z i * (z i)^k = 0 := by
  have hz (i : J) : z i ≠ 0 := by
    intro he
    have hu := (h.2.2.2.2.2 i).1
    simp [he] at hu
  let U := up a b
  let D := dn a b
  let M := mid
  have hu (i : J) := (coordinates h i).1
  have hd' (i : J) := (coordinates h i).2.1
  have hm (i : J) := (coordinates h i).2.2
  interval_cases k
  · rw [← sum_cubics hd D D D]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U,D,M,hu,hd',hm,weight]
    field_simp [hz] <;> ring
  · rw [← sum_cubics hd D D M]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U,D,M,hu,hd',hm,weight]
    field_simp [hz] <;> ring
  · rw [← sum_cubics hd D M M]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U,D,M,hu,hd',hm,weight]
    field_simp [hz] <;> ring
  · rw [← sum_cubics hd M M M]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U,D,M,hu,hd',hm,weight]
    field_simp [hz] <;> ring
  · rw [← sum_cubics hd U M M]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U,D,M,hu,hd',hm,weight]
    field_simp [hz] <;> ring
  · rw [← sum_cubics hd U U M]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U,D,M,hu,hd',hm,weight]
    field_simp [hz] <;> ring
  · rw [← sum_cubics hd U U U]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U,D,M,hu,hd',hm,weight]
    field_simp [hz] <;> ring

lemma weighted_poly (hd : Design3 Y) (h : conic8 Y a b z) (p : ℂ[X]) (hp : p.natDegree ≤ 6) :
    ∑ i,weight Y z i * p.eval (z i) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hh := power_moments hd h k (by have := Finset.mem_range.mp hk; omega)
  calc
    _ = p.coeff k * (∑ i,weight Y z i * (z i)^k) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = 0 := by rw [hh,mul_zero]

lemma weighted_D (z : Vec8) (w : Vec8) (i : J) :
    ∑ j,w j * (D z i).eval (z j) = w i*nodeDeriv z i := by
  rw [Finset.sum_eq_single i]
  · simp [D,root_eval,nodeDeriv]
  · intro j _ hji
    rw [show (D z i).eval (z j) = 0 from root_zero z (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩),mul_zero]
  · simp

lemma degree_D (z : Vec8) (i : J) : (D z i).natDegree = 7 := by
  simp [D,root_degree,J,Finset.card_erase_of_mem]
lemma monic_D (z : Vec8) (i : J) : (D z i).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
lemma all_weights (hd : Design3 Y) (hc : conic8 Y a b z) :
    ∃ K : ℂ, K ≠ 0 ∧ ∀ i, height Y i^3*nodeDeriv z i = K*(z i)^3 := by
  let w := weight Y z
  have dz (i : J) : z i ≠ 0 := by
    intro he; have ht := (hc.2.2.2.2.2 i).1; simp [he] at ht
  have dh (i : J) : height Y i ≠ 0 := by unfold height; exact_mod_cast (hc.2.2.2.2.2 i).2.1
  refine ⟨w 0 * nodeDeriv z 0, mul_ne_zero (div_ne_zero (pow_ne_zero _ (dh _))
    (pow_ne_zero _ (dz _))) (nd_ne hc.2.2.2.2.1 _),?_⟩
  intro i
  have hdeg : (D z i - D z 0).natDegree < 7 := by
    suffices (D z i - D z 0).natDegree ≤ 6 by omega
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_sub]
    by_cases he : n = 7
    · subst n
      have h₁ := (monic_D z i).coeff_natDegree
      have h₂ := (monic_D z 0).coeff_natDegree
      rw [degree_D] at h₁ h₂
      rw [h₁,h₂,sub_self]
    · have h7 : 7 < n := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by simpa [degree_D] using h7 : (D z i).natDegree < n),
          coeff_eq_zero_of_natDegree_lt (by simpa [degree_D] using h7 : (D z 0).natDegree < n),sub_self]
  have hh := weighted_poly hd hc (D z i - D z 0) (by omega)
  simp_rw [eval_sub,mul_sub] at hh
  rw [Finset.sum_sub_distrib,weighted_D,weighted_D,sub_eq_zero] at hh
  change height Y i^3*nodeDeriv z i = _*(z i)^3
  calc
    _ = (weight Y z i * nodeDeriv z i)*(z i)^3 := by
      unfold weight; field_simp [dz]
    _ = _ := by rw [hh]

lemma bilinear (hd : Design3 Y) (f g : Fin 3 → ℂ) :
    ∑ i,lin Y f i * lin Y g i = (8/3:ℂ) * ∑ k,f k*g k := by
  have expn (i : J) : lin Y f i * lin Y g i =
      ∑ a,∑ b, (f b*g a)*((Y i a:ℂ)*Y i b) := by
    simp only [lin,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
  have hcoord (a b : Fin 3) : (∑ i, (Y i a:ℂ)*Y i b) = if a=b then 8/3 else 0 := by
    by_cases hab : a=b
    · subst b
      have hdiag : (∑ i, (Y i a:ℂ)*Y i a) = (8/3:ℂ) := by
        have hr : (∑ i,Y i a *Y i a) = (8/3 : ℝ) := by simpa using hd.1.2 a a
        have hz := congrArg ((↑) : ℝ → ℂ) hr
        first
        | simpa using hz
        | push_cast at hz; exact hz
        | simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat] using hz
      simpa using hdiag
    · simp only [if_neg hab]; exact_mod_cast (by simpa [hab] using hd.1.2 a b : (∑ i,Y i a *Y i b) = 0)
  simp_rw [expn]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hcoord]
  simp [mul_ite]
  ring

lemma norm_identity (hy : Configuration Y) (hc : conic8 Y a b z) (i : J) :
    (height Y i)^2 * (Q (beta a b) (gamma a b)).eval (z i) = (z i)^2 := by
  have hz : z i ≠ 0 := by intro he; have ht := (hc.2.2.2.2.2 i).1; simp [he] at ht
  have hn : Y i 0^2 + Y i 1^2 + Y i 2^2 = 1 := by
    have hh := EuclideanSpace.real_norm_sq_eq (Y i)
    rw [hy.2 i,one_pow] at hh
    simpa [Fin.sum_univ_succ,add_assoc] using hh.symm
  have hn' : (Y i 0:ℂ)^2 + (Y i 1:ℂ)^2 + (height Y i)^2 = 1 := by unfold height; exact_mod_cast hn
  let x : ℂ := Y i 0
  let y : ℂ := Y i 1
  have ha : (a:ℂ) ≠ 0 := by exact_mod_cast hc.1.ne'
  have hb : (b:ℂ) ≠ 0 := by exact_mod_cast hc.2.1.ne'
  have hh := coordinates hc i
  have u1 : x/(a:ℂ) + Complex.I*y/(b:ℂ) = height Y i*z i := by
    have hh := hh.1; simpa [x,y,lin,up,Fin.sum_univ_succ,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hh
  have u2 : x/(a:ℂ) - Complex.I*y/(b:ℂ) = height Y i/z i := by
    have hh := hh.2.1; simpa [x,y,lin,dn,Fin.sum_univ_succ,div_eq_mul_inv,sub_eq_add_neg,mul_comm,mul_left_comm,mul_assoc] using hh
  field_simp [ha,hb,hz] at u1 u2
  have hx : 2*x*z i = a*height Y i*((z i)^2+1) := by
    apply mul_left_cancel₀ hb
    linear_combination z i*u1 + u2
  have hy' : 2*Complex.I*y*z i = b*height Y i*((z i)^2-1) := by
    apply mul_left_cancel₀ ha
    linear_combination z i*u1 - u2
  change x^2+y^2+(height Y i)^2=1 at hn'
  simp only [Q,beta,gamma,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  linear_combination -(2*x*z i + a*height Y i*((z i)^2+1))/4 * hx +
    (2*Complex.I*y*z i + b*height Y i*((z i)^2-1))/4 * hy' -
    (y*z i)^2 * Complex.I_sq + (z i)^2*hn'

lemma two_moments (hy : Configuration Y) (hd : Design3 Y) (hc : conic8 Y a b z) :
    Moments z (Q (beta a b) (gamma a b)) (moment a b) := by
  let q := Q (beta a b) (gamma a b)
  have hz (i : J) : z i ≠ 0 := by intro he; have ht := (hc.2.2.2.2.2 i).1; simp [he] at ht
  have hh (i : J) : height Y i ≠ 0 := by unfold height; exact_mod_cast (hc.2.2.2.2.2 i).2.1
  have hq (i : J) : q.eval (z i) = z i^2/height Y i^2 :=
    (eq_div_iff (pow_ne_zero _ (hh i))).mpr (by rw [mul_comm]; exact norm_identity hy hc i)
  have hu (i : J) := (coordinates hc i).1
  have hv (i : J) := (coordinates hc i).2.1
  have hm (i : J) := (coordinates hc i).2.2
  constructor
  · calc
      _ = ∑ i, lin Y (dn a b) i * lin Y (dn a b) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ / q.eval (z i) = _
        simp only [hq,hu,hv,hm]
        field_simp [hh,hz] <;> ring
      _ = _ := by rw [bilinear hd]; simp [moment,dn,Fin.sum_univ_succ,div_eq_mul_inv] <;> linear_combination (b:ℂ)⁻¹^2*Complex.I_sq
  · calc
      _ = ∑ i, lin Y (dn a b) i * lin Y (mid) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ / q.eval (z i) = _
        simp only [hq,hu,hv,hm]
        field_simp [hh,hz] <;> ring
      _ = _ := by rw [bilinear hd]; simp [dn,mid,Fin.sum_univ_succ,div_eq_mul_inv] <;> linear_combination (b:ℂ)⁻¹^2*(8/3:ℂ)*Complex.I_sq
  · calc
      _ = ∑ i, lin Y (mid) i * lin Y (mid) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ / q.eval (z i) = _
        simp only [hq,hu,hv,hm]
        field_simp [hh,hz] <;> ring
      _ = _ := by rw [bilinear hd]; simp [mid,Fin.sum_univ_succ,div_eq_mul_inv] <;> linear_combination (b:ℂ)⁻¹^2*(8/3:ℂ)*Complex.I_sq
  · calc
      _ = ∑ i, lin Y (up a b) i * lin Y (mid) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ / q.eval (z i) = _
        simp only [hq,hu,hv,hm]
        field_simp [hh,hz] <;> ring
      _ = _ := by rw [bilinear hd]; simp [up,mid,Fin.sum_univ_succ,div_eq_mul_inv] <;> linear_combination (b:ℂ)⁻¹^2*(8/3:ℂ)*Complex.I_sq

lemma double_bound {z : Vec8} (hz : Function.Injective z) (s : Finset J)
    (f : ℂ[X]) (hn : f ≠ 0)
    (h : ∀ i ∈ s, f.eval (z i) = 0 ∧ (derivative f).eval (z i) = 0) :
    2*s.card ≤ f.natDegree := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    let l : ℂ[X] := X-C (z i)
    have hln : l ≠ 0 := X_sub_C_ne_zero _
    have hroot := h i (Finset.mem_insert_self i s)
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hroot.1
    change f = l*g at hg
    have hg0 : g.eval (z i) = 0 := by
      simpa [hg,l,derivative_mul] using hroot.2
    obtain ⟨k,hk⟩ := dvd_iff_isRoot.mpr hg0
    change g = l*k at hk
    have hkn : k ≠ 0 := by intro e; apply hn; simp [hg,hk,e]
    have hgn : g ≠ 0 := by rw [hk]; exact mul_ne_zero hln hkn
    have hj := ih k hkn (fun j hj => by
      obtain ⟨h0,h1⟩ := h j (Finset.mem_insert_of_mem hj)
      have hl : l.eval (z j) ≠ 0 := by
        intro hel
        have hji : j = i := hz (sub_eq_zero.mp (by simpa [l] using hel))
        exact hi (hji ▸ hj)
      have hk0 : k.eval (z j) = 0 := by
        rw [hg,hk,eval_mul,eval_mul] at h0
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hl)).resolve_left hl
      refine ⟨hk0,?_⟩
      simp only [hg,hk,derivative_mul,eval_add,eval_mul,hk0,mul_zero,add_zero,zero_add] at h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hl)).resolve_left hl)
    rw [Finset.card_insert_of_notMem hi,hg,natDegree_mul hln hgn,hk,natDegree_mul hln hkn,
      show l.natDegree=1 from natDegree_X_sub_C _]
    omega

lemma degree_forces {z : Vec8} (hz : Function.Injective z) (f q : ℂ[X])
    (hq : q.natDegree = 4) (hn : ∀ i,q.eval (z i) ≠ 0) (hdiv : q ∣ f)
    (hd : f.natDegree ≤ 18)
    (hx : ∀ i, f.eval (z i) = 0 ∧ (derivative f).eval (z i) = 0) : f = 0 := by
  by_contra he
  obtain ⟨r,hr⟩ := hdiv
  have hq' : q ≠ 0 := by rintro rfl; simp at hq
  have hr' : r ≠ 0 := by rintro rfl; simp [hr] at he
  have hsum := double_bound hz Finset.univ r hr' (fun i _ => by
    obtain ⟨h0,h1⟩ := hx i
    rw [hr,eval_mul] at h0
    have hri := (mul_eq_zero.mp h0).resolve_left (hn i)
    refine ⟨hri,?_⟩
    rw [hr,derivative_mul,eval_add,eval_mul,eval_mul,hri,mul_zero,zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hn i))
  rw [hr,natDegree_mul hq' hr',hq] at hd
  simp only [Finset.card_univ,Fintype.card_fin,J] at hsum
  omega

end M329Aux
open M329Aux

theorem verifiedM329 : M329 := by
  intro Y a b z hy hd hc
  let u := beta a b
  let v := gamma a b
  let m := M329Aux.moment a b
  let p := P z
  let q := Q u v
  let t := T u v
  obtain ⟨hu,ha,hb⟩ := constants hc
  obtain ⟨k,hk,hw⟩ := all_weights hd hc
  have hz (i : Fin 8) : z i ≠ 0 := by
    intro he; have ht := (hc.2.2.2.2.2 i).1; simp [he] at ht
  have hn (i : Fin 8) : q.eval (z i) ≠ 0 := by
    intro he
    have hh := norm_identity hy hc i
    change _ * q.eval (z i) = _ at hh
    rw [he,mul_zero] at hh
    exact (pow_ne_zero 2 (hz i)) hh.symm
  have he (i : Fin 8) : ((derivative p).eval (z i))^2 = k^2*(q.eval (z i))^3 := by
    rw [show (derivative p).eval (z i) = nodeDeriv z i from P_deriv_at z i]
    have hgt : height Y i ≠ 0 := by unfold height; exact_mod_cast (hc.2.2.2.2.2 i).2.1
    have h2 := congrArg (fun x : ℂ => x^2) (hw i)
    have h3 := congrArg (fun x : ℂ => x^3) (norm_identity hy hc i)
    apply mul_left_cancel₀ (pow_ne_zero 6 hgt)
    change height Y i^6*((nodeDeriv z i)^2) = height Y i^6*(k^2*(q.eval (z i))^3)
    change (height Y i^2*q.eval (z i))^3 = _ at h3
    linear_combination h2 - k^2*h3
  have hdiv := diff_dvd (k^2) (congruence z u v m (two_moments hy hd hc) hn) (T_congruence ha hb)
  have heq := degree_forces hc.2.2.2.2.1 (difference p q t (k^2)) q (deg_Q v hu) hn hdiv
    (deg_diff (k^2) (degree_P z) (deg_Q v hu) (deg_T u v))
    (fun i => diff_roots p q t (k^2) (z i) (P_zero z i) (he i))
  have pp : p ≠ 0 := by intro h; have hp : p.natDegree = 8 := degree_P z; simp [h] at hp
  obtain ⟨h1,h2⟩ := final_coeff hu ha (annihilate p q t (k^2) pp heq)
  refine ⟨⟨k,hk,hw⟩,?_,?_⟩
  · simp only [p,coeff_P z (by decide : 3≤8),coeff_P z (by decide : 1≤8),
        beta,gamma] at h1
    push_cast
    exact h1
  · simp only [p,coeff_P z (by decide : 5≤8),coeff_P z (by decide : 1≤8),
        beta,gamma] at h2
    push_cast
    exact h2

end Sphere.Proofs
