import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity

/- Main constrained-variation proof: GPT-6.2 Astra Ultra.
   Twist-angle calculation: parallel GPT-6.2 Astra subagent, extending the
   analytic factor lemma developed in this worktree. -/
namespace Sphere.Proofs.M535Proof
open Sphere.Tasks Set Filter
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

private abbrev k : ℝ := Real.sqrt 2
private abbrev q : ℝ := codeQ
private abbrev R : ℝ := 1-q
private abbrev r : ℝ := Real.sqrt R
private abbrev h : ℝ := Real.sqrt q

private lemma ksq : k^2 = 2 := Real.sq_sqrt (by norm_num)
private lemma kk : (0:ℝ) < k := Real.sqrt_pos.2 (by norm_num)
private lemma kgt : (4:ℝ)/3 < k := by
  by_contra! hu
  nlinarith [ksq,mul_nonneg kk.le (sub_nonneg.mpr hu)]
private lemma qq : 0 < q := by change 0 < 1/(1+2*k); positivity
private lemma qden : q*(1+2*k) = 1 := by
  change (1/(1+2*k))*(1+2*k) = 1
  exact div_mul_cancel₀ 1 (by positivity)
private lemma qform : q = (2*k-1)/7 := by
  apply (eq_div_iff (by norm_num : (7:ℝ) ≠ 0)).2
  have e := congrArg (fun x : ℝ => (2*k-1)*x) qden
  linear_combination e - 4*q*ksq
private lemma Rq : R = 2*k*q := by linarith [qden]
private lemma RR : 0 < R := by rw [Rq]; exact mul_pos (mul_pos zero_lt_two kk) qq
private lemma rsq : r^2 = R := Real.sq_sqrt RR.le
private lemma hsq : h^2 = q := Real.sq_sqrt qq.le
private lemma rp : 0 < r := Real.sqrt_pos.2 RR
private lemma hp : 0 < h := Real.sqrt_pos.2 qq
private lemma Rc : R*(k/2) = 2*q := by
  rw [Rq]
  linear_combination q * ksq
private lemma R2 : R^2 = 8*q^2 := by
  rw [Rq]
  linear_combination 4*q^2 * ksq
private lemma kinv : 1/k = k/2 := by
  apply (div_eq_iff kk.ne').2
  linear_combination -ksq/2

private def C (a : ℝ) : Fin 8 → ℝ := ![1,a/2,0,-a/2,-1,-a/2,0,a/2]
private def S (a : ℝ) : Fin 8 → ℝ := ![0,a/2,1,a/2,0,-a/2,-1,-a/2]
private def sg : Fin 8 → ℝ := ![1,-1,1,-1,1,-1,1,-1]

private def P (i : Fin 8) : E :=
  xyz (r*C k i) (r*S k i) (h*sg i)

private lemma ip (x y : E) :
    ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,mul_comm]

private lemma normsq (x : E) : ‖x‖^2 = x 0^2+x 1^2+x 2^2 := by
  rw [← real_inner_self_eq_norm_sq,ip]
  ring

private lemma optP : optEight = P := by
  have ec : Real.cos (Real.pi / 4) = k/2 := Real.cos_pi_div_four
  have es : Real.sin (Real.pi / 4) = k/2 := Real.sin_pi_div_four
  have c3 : Real.cos (3*(Real.pi/4)) = -(k/2) := by
    rw [show 3*(Real.pi/4)=Real.pi/4+Real.pi/2 by ring,Real.cos_add,
      Real.cos_pi_div_two,Real.sin_pi_div_two,ec,es]
    ring
  have s3 : Real.sin (3*(Real.pi/4)) = k/2 := by
    rw [show 3*(Real.pi/4)=Real.pi/4+Real.pi/2 by ring,Real.sin_add,
      Real.cos_pi_div_two,Real.sin_pi_div_two,ec,es]
    ring
  have c6 : Real.cos (6*(Real.pi/4)) = 0 := by
    rw [show 6*(Real.pi/4)=Real.pi/2+Real.pi by ring,Real.cos_add_pi,Real.cos_pi_div_two,neg_zero]
  have s6 : Real.sin (6*(Real.pi/4)) = -1 := by
    rw [show 6*(Real.pi/4)=Real.pi/2+Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two]
  have c5 : Real.cos (5*(Real.pi/4)) = -(k/2) := by
    rw [show 5*(Real.pi/4)=Real.pi/4+Real.pi by ring,Real.cos_add_pi,ec]
  have s5 : Real.sin (5*(Real.pi/4)) = -(k/2) := by
    rw [show 5*(Real.pi/4)=Real.pi/4+Real.pi by ring,Real.sin_add_pi,es]
  have c7 : Real.cos (7*(Real.pi/4)) = k/2 := by
    rw [show 7*(Real.pi/4)=3*(Real.pi/4)+Real.pi by ring,Real.cos_add_pi,c3,neg_neg]
  have s7 : Real.sin (7*(Real.pi/4)) = -(k/2) := by
    rw [show 7*(Real.pi/4)=3*(Real.pi/4)+Real.pi by ring,Real.sin_add_pi,s3]
  funext i
  fin_cases i <;>
    norm_num [optEight,P,polar,C,S,sg,hsq,ec,es,c3,s3,c5,s5,c6,s6,c7,s7,
      show 2*(Real.pi/4)=Real.pi/2 by ring,show 4*(Real.pi/4)=Real.pi by ring] <;>
    (congr 1 <;> ring)

private lemma trigs (i : Fin 8) : (C k i)^2+(S k i)^2=1 := by
  fin_cases i <;> norm_num [C,S] <;> nlinarith [ksq]

private lemma step2 (i : Fin 8) :
    C k (i+2) = -S k i ∧ S k (i+2) = C k i ∧ sg (i+2)=sg i := by
  fin_cases i <;> norm_num [C,S,sg,Fin.add_def] <;>
    (try constructor) <;> ring

private lemma step4 (i : Fin 8) :
    C k (i+4) = -C k i ∧ S k (i+4) = -S k i ∧ sg (i+4)=sg i := by
  fin_cases i <;> norm_num [C,S,sg,Fin.add_def] <;>
    (try constructor) <;> ring

private lemma sg_sq (i : Fin 8) : sg i ^ 2 = 1 := by
  fin_cases i <;> norm_num [sg]

private def cl (i j : Fin 8) : Fin 3 :=
  if j.val-i.val = 4 then 2 else if j.val-i.val = 3 ∨ j.val-i.val = 5 then 1 else 0
private def valG (g : Fin 3) : ℝ := ![q,-3*q,2*q-1] g

set_option maxHeartbeats 2000000 in
private lemma gram (i j : Fin 8) (lt : i < j) :
    ⟪P i,P j⟫ = valG (cl i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at lt
  all_goals
    norm_num [P,C,S,sg,cl,valG,ip,xyz]
    nlinarith [rsq,hsq,ksq,Rc,congrArg (fun x => x*k/2) rsq,
      congrArg (fun x => x*(k/2)^2) rsq,
      congrArg (fun x => R*x/4) ksq]

private lemma fDer {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (softExp s) (Real.exp (s*t)) t := by
  have u := ((Real.hasDerivAt_exp (s*t)).comp t ((hasDerivAt_id' t).const_mul s))
  convert ((u.sub_const 1).div_const s) using 1
  · rfl
  · field_simp [hs] <;> ring

private lemma fDer2 {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    iteratedDeriv 2 (softExp s) t = s*Real.exp (s*t) := by
  have e : deriv (softExp s) = fun x => Real.exp (s*x) :=
    funext fun x => (fDer hs x).deriv
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,e]
  simpa [Function.comp_def,mul_comm] using
    ((Real.hasDerivAt_exp (s*t)).comp t ((hasDerivAt_id' t).const_mul s)).deriv

private lemma univ8 : (Finset.univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
private lemma beta_pos {s : ℝ} (hs : 0 < s) : 0 < eightBeta s := by
  let k := Real.sqrt (2:ℝ)
  let q := codeQ
  have ksq : k^2 = 2 := Real.sq_sqrt (by norm_num)
  have hk : 1 < k := by
    have kn : 0 ≤ k := Real.sqrt_nonneg _
    by_contra! h
    nlinarith [mul_nonneg kn (sub_nonneg.mpr h)]
  have kp : 0 < k := by linarith
  have hd : 0 < 1+2*k := by linarith
  have w : 0 ≤ 1/k := (one_div_pos.mpr kp).le
  have z : 0 ≤ 1-1/k := sub_nonneg.mpr ((div_le_iff₀ kp).mpr (by simpa using hk.le))
  have inverse : 4/k = 2*k := (div_eq_iff kp.ne').mpr (by nlinarith)
  have qden : q*(1+2*k) = 1 := by
    change (1/(1+2*k))*(1+2*k) = 1
    field_simp [hd.ne']
  have m : (1/k)*q + (1-1/k)*(-3*q) = (2*k-3)*q := by
    calc
      _ = (4/k-3)*q := by ring
      _ = _ := by rw [inverse]
  have strict : 2*q-1 < (2*k-3)*q := by
    have e : ((2*k-3)*q-(2*q-1))*(1+2*k) = 4*(k-1) := by
      calc
        _ = (2*k-5)*(q*(1+2*k))+(1+2*k) := by ring
        _ = _ := by rw [qden]; ring
    by_contra! bad
    have neg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) hd.le
    linarith [e]
  have h := convexOn_exp.2 (Set.mem_univ (s*q)) (Set.mem_univ (s*(-3*q))) w z
    (by ring : 1/k + (1-1/k) = 1)
  change Real.exp ((1/k)*(s*q)+(1-1/k)*(s*(-3*q))) ≤
    (1/k)*Real.exp (s*q)+(1-1/k)*Real.exp (s*(-3*q)) at h
  have e : (1/k)*(s*q)+(1-1/k)*(s*(-3*q)) = s*((2*k-3)*q) := by
    calc
      _ = s*((1/k)*q+(1-1/k)*(-3*q)) := by ring
      _ = _ := congrArg (fun r => s*r) m
  rw [e] at h
  have pos := (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left strict hs)).trans_le h
  change 0 < Real.exp (s*q)/k + (1-1/k)*Real.exp (s*(-3*q)) - Real.exp (s*(2*q-1))
  linarith [pos,show Real.exp (s*q)/k = (1/k)*Real.exp (s*q) by ring]


private def es (s : ℝ) (g : Fin 3) := Real.exp (s*valG g)

private def edgeSum (F : Fin 8 → Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j

private lemma sum8 (F : Fin 8 → ℝ) : (∑ i : Fin 8,F i) = F 0+F 1+F 2+F 3+F 4+F 5+F 6+F 7 := by
  norm_num [univ8,add_assoc]

private lemma edgeEval (F : Fin 8 → Fin 8 → ℝ) : edgeSum F =
  F 0 1+F 0 2+F 0 3+F 0 4+F 0 5+F 0 6+F 0 7+
  F 1 2+F 1 3+F 1 4+F 1 5+F 1 6+F 1 7+
  F 2 3+F 2 4+F 2 5+F 2 6+F 2 7+
  F 3 4+F 3 5+F 3 6+F 3 7+
  F 4 5+F 4 6+F 4 7+F 5 6+F 5 7+F 6 7 := by
  simp only [edgeSum,Finset.sum_filter,sum8]
  norm_num [Fin.lt_def,add_assoc]

private lemma edgeCong {F G : Fin 8 → Fin 8 → ℝ}
    (e : ∀ i j, i < j → F i j = G i j) : edgeSum F = edgeSum G := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact e i j (Finset.mem_filter.mp hj).2

private lemma betaEq (s : ℝ) :
    eightBeta s = (k/2)*es s 0+(1-k/2)*es s 1-es s 2 := by
  change Real.exp (s*q)/k+(1-1/k)*Real.exp (s*(-3*q))-Real.exp (s*(2*q-1)) = _
  unfold es
  change _ = (k/2)*Real.exp (s*q)+(1-k/2)*Real.exp (s*(-3*q))-Real.exp (s*(2*q-1))
  rw [div_eq_mul_inv,← one_div,kinv]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma station (s : ℝ) (hs : s ≠ 0) (v : Points 8) (ht : Tangent P v) :
    firstVar (softExp s) P v+eightBeta s*(∑ i : Fin 8, edgeD P v i (i+2)) = 0 := by
  have e : firstVar (softExp s) P v =
      edgeSum (fun i j => es s (cl i j)*edgeD P v i j) := by
    apply edgeCong
    intro i j hij
    rw [(fDer hs _).deriv,gram i j hij]
    rfl
  let lam := k*es s 0-k*es s 1-es s 2
  rw [e,betaEq]
  calc
    _ = lam*(∑ i : Fin 8, ⟪P i,v i⟫) := by
      simp only [edgeEval,sum8]
      norm_num [Fin.lt_def,Fin.add_def,cl,edgeD,P,ip,xyz,C,S,sg,lam]
      linear_combination (-(es s 0-es s 1)*r/2)*
        (v 1 0+v 1 1-v 3 0+v 3 1-v 5 0-v 5 1+v 7 0-v 7 1)*ksq
    _ = 0 := by
      have z : (∑ i : Fin 8, ⟪P i,v i⟫) = 0 := Finset.sum_eq_zero fun i _ => ht i
      rw [z,mul_zero]

private def W (a b c d : ℝ) : Fin 8 → ℝ := ![a,b,c,d,-a,-b,-c,-d]

private def U (k : ℝ) (w : Fin 8 → ℝ) (i : Fin 8) :=
  -C k i * w i + S k i*w (i+2)
private def V (k : ℝ) (w : Fin 8 → ℝ) (i : Fin 8) :=
  -S k i * w i - C k i*w (i+2)
private def Z (w : Fin 8 → ℝ) (i : Fin 8) := sg i*w i

private lemma oddCoord {v : Points 8} (ht : Tangent P v)
    (edge : ∀ i, edgeD P v i (i+2)=0)
    (odd : ∀ i, v (i+4) = -(halfTurn (xyz 0 0 1) (v i))) :
    ∃ a b c d : ℝ, let w := W a b c d
      (∀ i, r*v i 0=h*U k w i) ∧ (∀ i, r*v i 1=h*V k w i) ∧
        (∀ i, v i 2=Z w i) := by
  have odd0 (i) : v (i+4) 0 = v i 0 := by
    have e := congrArg (fun x : E => x 0) (odd i)
    simpa [halfTurn,xyz,ip] using e
  have odd1 (i) : v (i+4) 1 = v i 1 := by
    have e := congrArg (fun x : E => x 1) (odd i)
    simpa [halfTurn,xyz,ip] using e
  have odd2 (i) : v (i+4) 2 = -(v i 2) := by
    have e := congrArg (fun x : E => x 2) (odd i)
    simp [halfTurn,xyz,ip] at e
    linarith
  let w0 : Fin 8 → ℝ := fun i => sg i*v i 2
  let p0 : Fin 8 → ℝ := fun i => r*(-S k i*v i 0+C k i*v i 1)
  have wo (i) : w0 (i+4) = -w0 i := by
    dsimp [w0]
    rw [(step4 i).2.2,odd2]
    ring
  have po (i) : p0 (i+4) = -p0 i := by
    dsimp [p0]
    rw [(step4 i).1,(step4 i).2.1,odd0,odd1]
    ring
  have plus (i : Fin 8) : i+2+2=i+4 := by rw [add_assoc]; rfl
  have pj (i) : p0 i-p0 (i+2)+h*(w0 i+w0 (i+2)) = 0 := by
    have e := edge i
    simp [edgeD,ip,P,xyz] at e
    rw [(step2 i).1,(step2 i).2.1,(step2 i).2.2] at e
    dsimp [p0,w0]
    rw [(step2 i).1,(step2 i).2.1,(step2 i).2.2]
    linear_combination e
  have pe (i) : p0 i = -h*w0 (i+2) := by
    have u := pj i
    have z := pj (i+2)
    rw [plus,wo,po] at z
    linarith
  let w := W (w0 0) (w0 1) (w0 2) (w0 3)
  have we : w = w0 := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (wo 0).symm
    · exact (wo 1).symm
    · exact (wo 2).symm
    · exact (wo 3).symm
  refine ⟨w0 0,w0 1,w0 2,w0 3,?_,?_,?_⟩
  · intro i
    change r*v i 0=h*U k w i
    have t := ht i
    simp [ip,P,xyz] at t
    have e := pe i
    dsimp [p0] at e
    rw [U,we]
    dsimp [w0]
    linear_combination C k i*t-S k i*e-(r*v i 0)*(trigs i)
  · intro i
    change r*v i 1=h*V k w i
    have t := ht i
    simp [ip,P,xyz] at t
    have e := pe i
    dsimp [p0] at e
    rw [V,we]
    dsimp [w0]
    linear_combination S k i*t+C k i*e-(r*v i 1)*(trigs i)
  · intro i
    change v i 2 = Z w i
    rw [Z,we]
    dsimp [w0]
    linear_combination -(v i 2)*sg_sq i

private def A (k a b d : ℝ) := a+(k/2)*(b-d)
private def B (k b c d : ℝ) := c+(k/2)*(b+d)

private lemma rotationalZero {v : Points 8} {a b c d : ℝ}
    (hx : ∀ i, r*v i 0=h*U k (W a b c d) i)
    (hy : ∀ i, r*v i 1=h*V k (W a b c d) i)
    (hz : ∀ i, v i 2=Z (W a b c d) i)
    (ha : A k a b d = 0) (hb : B k b c d = 0) :
    Rotational P v := by
  let L : E → E := fun x => xyz (-(a/r)*x 2) (-(c/r)*x 2) ((a/r)*x 0+(c/r)*x 1)
  refine ⟨{ toFun:=L, map_add':=?_,map_smul':=?_},?_,?_⟩
  · intro x y
    ext j; fin_cases j <;> simp [L,xyz] <;> ring
  · intro t x
    ext j; fin_cases j <;> simp [L,xyz] <;> ring
  · intro x y
    change ⟪L x,y⟫+⟪x,L y⟫ = 0
    simp [ip,L,xyz]
    ring
  · intro i
    change v i = L (P i)
    have mode (j : Fin 8) : W a b c d j = sg j*(a*C k j+c*S k j) := by
      unfold A at ha
      unfold B at hb
      have ea : a = -(k/2)*(b-d) := by linarith
      have eb : c = -(k/2)*(b+d) := by linarith
      fin_cases j <;> norm_num [W,sg,C,S] <;> rw [ea,eb] <;>
        solve | ring | linear_combination (-b/2)*ksq |
          linear_combination (-d/2)*ksq |
          linear_combination (b/2)*ksq |
          linear_combination (d/2)*ksq
    have w1 := mode i
    have w2 := mode (i+2)
    rw [(step2 i).1,(step2 i).2.1,(step2 i).2.2] at w2
    have ex := hx i
    have ey := hy i
    rw [U,w1,w2] at ex
    rw [V,w1,w2] at ey
    have tx : r*v i 0 = -h*sg i*a := by
      linear_combination ex-h*sg i*a*(trigs i)
    have ty : r*v i 1 = -h*sg i*c := by
      linear_combination ey-h*sg i*c*(trigs i)
    have tz : v i 2 = a*C k i+c*S k i := by
      have e := hz i
      rw [Z,w1] at e
      linear_combination e+(a*C k i+c*S k i)*sg_sq i
    ext j
    fin_cases j
    · change v i 0 = -(a/r)*(h*sg i)
      apply (mul_left_cancel₀ rp.ne')
      rw [tx]
      field_simp [rp.ne'] <;> ring
    · change v i 1 = -(c/r)*(h*sg i)
      apply (mul_left_cancel₀ rp.ne')
      rw [ty]
      field_simp [rp.ne'] <;> ring
    · change v i 2 = (a/r)*(r*C k i)+(c/r)*(r*S k i)
      rw [tz]
      field_simp [rp.ne'] <;> ring

private def Qk (k : ℝ) := (2*k-1)/7
private def Rk (k : ℝ) := 1-Qk k
private def Gk (k : ℝ) : Fin 3 → ℝ := ![Qk k,-3*Qk k,2*Qk k-1]

private lemma eqQk : Qk k=q := qform.symm
private lemma eqRk : Rk k=R := by rw [Rk,eqQk]
private lemma eqGk : Gk k = valG := by unfold Gk valG;rw [eqQk]

private def J (k : ℝ) (w : Fin 8 → ℝ) (i j : Fin 8) :=
  C k i*U k w j+S k i*V k w j+sg i*Z w j+
    C k j*U k w i+S k j*V k w i+sg j*Z w i

private def WD (k : ℝ) (w : Fin 8 → ℝ) (i j : Fin 8) :=
  Qk k*(U k w i*U k w j+V k w i*V k w j)+Rk k*Z w i*Z w j

private def T (k : ℝ) (w : Fin 8 → ℝ) (i j : Fin 8) :=
  2*WD k w i j-Gk k (cl i j)*(WD k w i i+WD k w j j)

private def qcoef (k t e0 e1 : ℝ) :=
  t*((16+80*k)/49)*e0+(t*((-272+208*k)/49)+16*Qk k)*e1

private def sqAB (k a b c d : ℝ) := (A k a b d)^2+(B k b c d)^2

/- Exact finite quadratic-form identity after eliminating active-edge
constraints. Reduction is in the polynomial ring modulo k² = 2. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma certificate (a b c d t e0 e1 e2 : ℝ) :
    let w := W a b c d
    let g : Fin 3 → ℝ := ![e0,e1,e2]
    edgeSum (fun i j => g (cl i j)*(t*Rk k*Qk k*(J k w i j)^2+T k w i j))+
      ((k/2)*e0+(1-k/2)*e1-e2)*(∑ i : Fin 8,T k w i (i+2)) =
      qcoef k t e0 e1*sqAB k a b c d := by
  simp only [edgeEval,sum8]
  norm_num [Fin.lt_def,Fin.add_def,J,T,WD,Gk,W,U,V,Z,C,S,sg,
    cl,A,B,Qk,Rk,qcoef,sqAB]
  linear_combination (e0*(t*(-2*(4*a^2*k^2 - 10*a^2*k - 12*a^2 + 4*a*b*k^2 - 2*a*b*k - 8*a*b - 4*a*d*k^2 + 2*a*d*k + 8*a*d + 2*b^2*k^4 - 9*b^2*k^3 + 4*b^2*k^2 + 28*b^2*k - 16*b^2 + 4*b*c*k^2 - 2*b*c*k - 8*b*c + 4*c^2*k^2 - 10*c^2*k - 12*c^2 + 4*c*d*k^2 - 2*c*d*k - 8*c*d + 2*d^2*k^4 - 9*d^2*k^3 + 4*d^2*k^2 + 28*d^2*k - 16*d^2)/49)+(-4*(2*a^2*k - a^2 - 28*a*b + 28*a*d + 2*b^2*k^3 - b^2*k^2 - 16*b^2*k + 8*b^2 - 28*b*c + 2*c^2*k - c^2 - 28*c*d + 2*d^2*k^3 - d^2*k^2 - 16*d^2*k + 8*d^2)/49)) +
      e1*(t*(-4*(2*a^2*k^2 - 13*a^2*k + 30*a^2 - 2*a*b*k^2 + 17*a*b*k + 4*a*b + 2*a*d*k^2 - 17*a*d*k - 4*a*d + 2*b^2*k^2 + 13*b^2*k - 4*b^2 - 2*b*c*k^2 + 17*b*c*k + 4*b*c + 2*c^2*k^2 - 13*c^2*k + 30*c^2 - 2*c*d*k^2 + 17*c*d*k + 4*c*d + 2*d^2*k^2 + 13*d^2*k - 4*d^2)/49)+(4*(2*a^2*k - a^2 - 28*a*b + 28*a*d + 2*b^2*k^3 - b^2*k^2 - 16*b^2*k + 8*b^2 - 28*b*c + 2*c^2*k - c^2 - 28*c*d + 2*d^2*k^3 - d^2*k^2 - 16*d^2*k + 8*d^2)/49))) * ksq

private lemma coordEdge {v : Points 8} {w : Fin 8 → ℝ}
    (hx : ∀ i,r*v i 0=h*U k w i) (hy : ∀ i,r*v i 1=h*V k w i)
    (hz : ∀ i,v i 2=Z w i) (i j : Fin 8) :
    edgeD P v i j=h*J k w i j := by
  simp [edgeD,ip,P,xyz,J]
  linear_combination C k i*hx j + S k i*hy j + h*sg i*hz j +
    C k j*hx i + S k j*hy i + h*sg j*hz i

private lemma coordDot {v : Points 8} {w : Fin 8 → ℝ}
    (hx : ∀ i,r*v i 0=h*U k w i) (hy : ∀ i,r*v i 1=h*V k w i)
    (hz : ∀ i,v i 2=Z w i) (i j : Fin 8) :
    R*⟪v i,v j⟫=WD k w i j := by
  calc
    _ = (r*v i 0)*(r*v j 0)+(r*v i 1)*(r*v j 1)+R*v i 2*v j 2 := by
      rw [ip,← rsq]
      ring
    _ = _ := by
      rw [hx,hx,hy,hy,hz,hz,WD,eqQk,eqRk,← hsq]
      ring

private lemma coordT {v : Points 8} {w : Fin 8 → ℝ}
    (hx : ∀ i,r*v i 0=h*U k w i) (hy : ∀ i,r*v i 1=h*V k w i)
    (hz : ∀ i,v i 2=Z w i) (i j : Fin 8) :
    R*(2*⟪v i,v j⟫-valG (cl i j)*(‖v i‖^2+‖v j‖^2))=T k w i j := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,T,eqGk]
  linear_combination 2*coordDot hx hy hz i j -
    valG (cl i j)*(coordDot hx hy hz i i+coordDot hx hy hz j j)

private lemma stepCl (i : Fin 8) : cl i (i+2)=0 := by fin_cases i <;> decide

private lemma edgeMul (c : ℝ) (F : Fin 8 → Fin 8 → ℝ) :
    c*edgeSum F=edgeSum (fun i j => c*F i j) := by
  simp only [edgeSum,Finset.mul_sum]

private lemma odd_formula {s : ℝ} (hs : s ≠ 0) {v : Points 8} {a b c d : ℝ}
    (hx : ∀ i,r*v i 0=h*U k (W a b c d) i)
    (hy : ∀ i,r*v i 1=h*V k (W a b c d) i)
    (hz : ∀ i,v i 2=Z (W a b c d) i) :
    R*secondVar (softExp s) P v+
      R*(eightBeta s*∑ i : Fin 8,(2*⟪v i,v (i+2)⟫-q*(‖v i‖^2+‖v (i+2)‖^2))) =
      qcoef k s (es s 0) (es s 1)*sqAB k a b c d := by
  let w := W a b c d
  have first :
      R*secondVar (softExp s) P v =
        edgeSum (fun i j => es s (cl i j)*(s*Rk k*Qk k*(J k w i j)^2+T k w i j)) := by
    change R*edgeSum _ = _
    rw [edgeMul]
    apply edgeCong
    intro i j lt
    rw [gram i j lt,(fDer hs _).deriv,fDer2 hs,coordEdge hx hy hz]
    change R*(s*(es s (cl i j))*(h*J k w i j)^2+
      (es s (cl i j))*(2*⟪v i,v j⟫-valG (cl i j)*(‖v i‖^2+‖v j‖^2))) = _
    have e := coordT hx hy hz i j
    rw [mul_pow,hsq,eqQk,eqRk]
    linear_combination es s (cl i j) * e
  have adjust :
      R*(eightBeta s*∑ i : Fin 8,(2*⟪v i,v (i+2)⟫-q*(‖v i‖^2+‖v (i+2)‖^2))) =
        eightBeta s*∑ i : Fin 8,T k w i (i+2) := by
    rw [mul_left_comm R (eightBeta s),Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [stepCl,valG] using (coordT hx hy hz i (i+2))
  rw [first,adjust,betaEq]
  have ef (l : Fin 3) : es s l = (![es s 0,es s 1,es s 2] : Fin 3 → ℝ) l := by
    fin_cases l <;> rfl
  have fe : edgeSum (fun i j => es s (cl i j)*(s*Rk k*Qk k*(J k w i j)^2+T k w i j)) =
      edgeSum (fun i j => (![es s 0,es s 1,es s 2] : Fin 3 → ℝ) (cl i j)*
        (s*Rk k*Qk k*(J k w i j)^2+T k w i j)) := by
    apply edgeCong
    intro i j _
    rw [ef (cl i j)]
  rw [fe]
  exact certificate a b c d s (es s 0) (es s 1) (es s 2)

private lemma oddPositive {s : ℝ} (hs : 0 < s) (v : Points 8)
    (ht : Tangent P v) (rot : ¬ Rotational P v)
    (edge : ∀ i, edgeD P v i (i+2)=0)
    (odd : ∀ i, v (i+4)=-(halfTurn (xyz 0 0 1) (v i))) :
    0 < secondVar (softExp s) P v+
      eightBeta s*∑ i : Fin 8,(2*⟪v i,v (i+2)⟫-q*(‖v i‖^2+‖v (i+2)‖^2)) := by
  obtain ⟨a,b,c,d,hx,hy,hz⟩ := oddCoord ht edge odd
  have sqpos : 0 < sqAB k a b c d := by
    by_contra! hn
    have ha : A k a b d = 0 := by
      have e : (A k a b d)^2 ≤ 0 := by unfold sqAB at hn; nlinarith [sq_nonneg (B k b c d)]
      simpa only [sq_nonpos_iff] using e
    have hb : B k b c d = 0 := by
      have e : (B k b c d)^2 ≤ 0 := by unfold sqAB at hn; nlinarith [sq_nonneg (A k a b d)]
      simpa only [sq_nonpos_iff] using e
    exact rot (rotationalZero hx hy hz ha hb)
  have coef0 : 0 < (16+80*k)/49 := by linarith [kk]
  have coef1 : 0 < (-272+208*k)/49 := by linarith [kgt]
  have ec0 : 0 < es s 0 := Real.exp_pos _
  have ec1 : 0 < es s 1 := Real.exp_pos _
  have qc : 0 < qcoef k s (es s 0) (es s 1) := by
    unfold qcoef
    rw [eqQk]
    exact add_pos (mul_pos (mul_pos hs coef0) ec0)
      (mul_pos (add_pos (mul_pos hs coef1) (mul_pos (by norm_num) qq)) ec1)
  have e := odd_formula hs.ne' hx hy hz
  rw [← mul_add] at e
  apply (mul_pos_iff_of_pos_left RR).mp
  rw [e]
  exact mul_pos qc sqpos

end
end Sphere.Proofs.M535Proof

namespace Sphere.Proofs.M535Gamma
open Sphere.Tasks Set Filter
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

private abbrev Q := codeQ
private abbrev W : ℝ := 1-Q
private abbrev K : ℝ := Real.sqrt 2
private abbrev H : ℝ := Real.sqrt Q
private abbrev L : ℝ := Real.sqrt W

private lemma gQ : 0 < Q := by change 0 < 1/(1+2*K); positivity
private lemma gK : 0 < K := Real.sqrt_pos.2 (by norm_num)
private lemma gK2 : K^2=2 := Real.sq_sqrt (by norm_num)
private lemma gWK : W=2*K*Q := by
  have hh : Q*(1+2*K)=1 := div_mul_cancel₀ 1 (by positivity)
  change 1-Q=2*K*Q
  linear_combination -hh
private lemma gW : 0 < W := by rw [gWK]; exact mul_pos (mul_pos zero_lt_two gK) gQ
private lemma gW2 : W^2=8*Q^2 := by rw [gWK]; linear_combination 4*Q^2*gK2
private lemma gWK2 : W*(K/2)=2*Q := by rw [gWK]; linear_combination Q*gK2
private lemma gH2 : H^2=Q := Real.sq_sqrt gQ.le
private lemma gL2 : L^2=W := Real.sq_sqrt gW.le

private def gammaX (u v : ℝ) : Fin 8 → ℝ := ![1,u,0,-v,-1,-u,0,v]
private def gammaY (u v : ℝ) : Fin 8 → ℝ := ![0,v,1,u,0,-v,-1,-u]
private def gammaZ : Fin 8 → ℝ := ![1,-1,1,-1,1,-1,1,-1]
private def gammaP (u v : ℝ) (i : Fin 8) : E :=
  xyz (L*gammaX u v i) (L*gammaY u v i) (H*gammaZ i)

private lemma gInner (x y z a b c : ℝ) :
    ⟪xyz x y z,xyz a b c⟫ = x*a+y*b+z*c := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [xyz,RCLike.inner_apply,mul_comm]

private lemma gammaConfig (t : ℝ) :
    inHalf Q 0 0 t = gammaP (Real.cos (Real.pi/4+t)) (Real.sin (Real.pi/4+t)) := by
  let θ := Real.pi/4+t
  have cs : Real.cos (θ+Real.pi/2) = -Real.sin θ := by
    rw [Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two];ring
  have ss : Real.sin (θ+Real.pi/2) = Real.cos θ := by
    rw [Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two];ring
  have c3 : Real.cos (θ+3*Real.pi/2) = Real.sin θ := by
    rw [show θ+3*Real.pi/2 = (θ+Real.pi/2)+Real.pi by ring,Real.cos_add_pi,cs,neg_neg]
  have s3 : Real.sin (θ+3*Real.pi/2) = -Real.cos θ := by
    rw [show θ+3*Real.pi/2 = (θ+Real.pi/2)+Real.pi by ring,Real.sin_add_pi,ss]
  have c30 : Real.cos (3*Real.pi/2) = 0 := by
    rw [show 3*Real.pi/2 = Real.pi/2+Real.pi by ring,Real.cos_add_pi,Real.cos_pi_div_two,neg_zero]
  have s30 : Real.sin (3*Real.pi/2) = -1 := by
    rw [show 3*Real.pi/2 = Real.pi/2+Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two]
  change inHalf Q 0 0 t = gammaP (Real.cos θ) (Real.sin θ)
  have eq : (Real.pi/4+t)=θ := rfl
  funext i
  fin_cases i <;>
    simp [inHalf,gammaP,gammaX,gammaY,gammaZ,polar,eq,cs,ss,c3,s3,c30,s30,gH2,mul_neg]

private lemma gammaGram (u v : ℝ) (i j : Fin 8) :
    ⟪gammaP u v i,gammaP u v j⟫ =
      W*(gammaX u v i*gammaX u v j + gammaY u v i*gammaY u v j) + Q*(gammaZ i*gammaZ j) := by
  rw [gammaP,gammaP,gInner]
  calc
    _ = L^2*(gammaX u v i*gammaX u v j + gammaY u v i*gammaY u v j) + H^2*(gammaZ i*gammaZ j) := by ring
    _ = _ := by rw [gL2,gH2]

private lemma univ8G : (Finset.univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide

private def gTag : Fin 8 → Fin 8 → Fin 6 := ![
  ![0,2,0,5,1,4,0,3],
  ![2,0,3,0,4,1,5,0],
  ![0,3,0,2,0,5,1,4],
  ![5,0,2,0,3,0,4,1],
  ![1,4,0,3,0,2,0,5],
  ![4,1,5,0,2,0,3,0],
  ![0,5,1,4,0,3,0,2],
  ![3,0,4,1,5,0,2,0]]
private def gEdge (u v : ℝ) : Fin 6 → ℝ :=
  ![Q,2*Q-1,W*u-Q,W*v-Q,-W*u-Q,-W*v-Q]

private lemma gGramUpper (u v : ℝ) (ht : u^2+v^2=1) (i j : Fin 8) (hij : i<j) :
    ⟪gammaP u v i,gammaP u v j⟫ = gEdge u v (gTag i j) := by
  rw [gammaGram]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  all_goals norm_num [gTag,gEdge,gammaX,gammaY,gammaZ]
  all_goals try simp only [or_true]
  all_goals try (ring_nf; simp)
  all_goals nlinarith only [ht,congrArg (fun c => Q*c) ht]

private def gJ : Fin 8 → Finset (Fin 8) := ![
  {1,2,3,4,5,6,7},{2,3,4,5,6,7},{3,4,5,6,7},{4,5,6,7},
  {5,6,7},{6,7},{7},∅]
private lemma gJ_eq : ∀ i : Fin 8, Finset.univ.filter (fun j => i<j)=gJ i := by decide

set_option maxRecDepth 2048 in
private lemma gEnergySums (V : Fin 6 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i<j), V (gTag i j)) =
      8*V 0+4*V 1+4*(V 2+V 3+V 4+V 5) := by
  let v : Fin 8 → ℝ := ![V 2+V 0+V 5+V 1+V 4+V 0+V 3,
        V 3+V 0+V 4+V 1+V 5+V 0,
        V 2+V 0+V 5+V 1+V 4,V 3+V 0+V 4+V 1,
        V 2+V 0+V 5,V 3+V 0,V 2,0]
  have e (i : Fin 8) :
      (∑ j ∈ Finset.univ.filter (fun j => i<j), V (gTag i j)) = v i := by
    rw [gJ_eq]
    fin_cases i <;> norm_num [gJ,gTag,v,Finset.sum_insert]
    all_goals ring
  calc
    _ = ∑ i : Fin 8, v i := Finset.sum_congr rfl (fun i _ => e i)
    _ = _ := by rw [univ8G]; norm_num [v,Finset.sum_insert]; ring
private lemma gammaEnergy (f : ℝ → ℝ) (t : ℝ) :
    let u := Real.cos (Real.pi/4+t)
    let v := Real.sin (Real.pi/4+t)
    Energy (dot f) (inHalf Q 0 0 t) =
      8*f Q+4*f (2*Q-1)+4*(f (W*u-Q)+f (W*v-Q)+f (-W*u-Q)+f (-W*v-Q)) := by
  let u := Real.cos (Real.pi/4+t)
  let v := Real.sin (Real.pi/4+t)
  have ht : u^2+v^2=1 := Real.cos_sq_add_sin_sq _
  rw [gammaConfig]
  unfold Energy dot
  calc
    _ = ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i<j), f (gEdge u v (gTag i j)) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => ?_))
      rw [gGramUpper u v ht i j (Finset.mem_filter.mp hj).2]
    _ = _ := by simpa [gEdge] using gEnergySums (fun i => f (gEdge u v i))

private lemma gSoft {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (softExp s) (Real.exp (s*t)) t := by
  have u := ((Real.hasDerivAt_exp (s*t)).comp t ((hasDerivAt_id' t).const_mul s))
  convert ((u.sub_const 1).div_const s) using 1
  · rfl
  · simp only [mul_one]; field_simp

private lemma gDrv {s : ℝ} (hs : s ≠ 0) (A B : ℝ) (x : ℝ) :
    HasDerivAt
      (fun t => softExp s (A*Real.cos (Real.pi/4+t) + B*Real.sin (Real.pi/4+t)-Q))
      (Real.exp (s*(A*Real.cos (Real.pi/4+x) + B*Real.sin (Real.pi/4+x)-Q)) *
        (-A*Real.sin (Real.pi/4+x)+B*Real.cos (Real.pi/4+x))) x := by
  have e := (hasDerivAt_id' x).const_add (Real.pi/4)
  have ca := ((Real.hasDerivAt_cos (Real.pi/4+x)).comp x e).const_mul A
  have cb := ((Real.hasDerivAt_sin (Real.pi/4+x)).comp x e).const_mul B
  have hh := (ca.add cb).sub_const Q
  convert (gSoft hs _).comp x hh using 1 <;> simp [Function.comp_def] <;> ring

private lemma gD2 (s : ℝ) (A B x : ℝ) :
    HasDerivAt
      (fun t => Real.exp (s*(A*Real.cos (Real.pi/4+t) + B*Real.sin (Real.pi/4+t)-Q)) *
        (-A*Real.sin (Real.pi/4+t)+B*Real.cos (Real.pi/4+t)))
      (Real.exp (s*(A*Real.cos (Real.pi/4+x) + B*Real.sin (Real.pi/4+x)-Q)) *
        (s*(-A*Real.sin (Real.pi/4+x)+B*Real.cos (Real.pi/4+x))^2 -
          (A*Real.cos (Real.pi/4+x)+B*Real.sin (Real.pi/4+x)))) x := by
  have e := (hasDerivAt_id' x).const_add (Real.pi/4)
  have u := (Real.hasDerivAt_cos (Real.pi/4+x)).comp x e
  have v := (Real.hasDerivAt_sin (Real.pi/4+x)).comp x e
  have hh := (((u.const_mul A).add (v.const_mul B)).sub_const Q).const_mul s
  have zz := (Real.hasDerivAt_exp _).comp x hh
  convert zz.mul ((v.const_mul (-A)).add (u.const_mul B)) using 1
  · rfl
  · simp [Function.comp_def]; ring

private lemma gEnergyD (s : ℝ) (hs : s ≠ 0) (x : ℝ) :
    deriv (fun t => Energy (dot (softExp s)) (inHalf Q 0 0 t)) x =
      4*((Real.exp (s*(W*Real.cos (Real.pi/4+x)-Q))*(-W*Real.sin (Real.pi/4+x)))+
        (Real.exp (s*(W*Real.sin (Real.pi/4+x)-Q))*(W*Real.cos (Real.pi/4+x)))+
        (Real.exp (s*(-W*Real.cos (Real.pi/4+x)-Q))*(W*Real.sin (Real.pi/4+x)))+
        (Real.exp (s*(-W*Real.sin (Real.pi/4+x)-Q))*(-W*Real.cos (Real.pi/4+x)))) := by
  have eq := funext (gammaEnergy (softExp s))
  rw [eq]
  have a := gDrv hs W 0 x
  have b := gDrv hs 0 W x
  have c := gDrv hs (-W) 0 x
  have d := gDrv hs 0 (-W) x
  simpa using (((((a.add b).add c).add d).const_mul 4).const_add
    (8*softExp s Q+4*softExp s (2*Q-1))).deriv

private lemma gEnergyD2 (s : ℝ) (hs : s ≠ 0) :
    eightGamma s =
      8*(Real.exp (s*Q)*(4*s*Q^2-2*Q)+Real.exp (s*(-3*Q))*(4*s*Q^2+2*Q)) := by
  have a := gD2 s W 0 0
  have b := gD2 s 0 W 0
  have c := gD2 s (-W) 0 0
  have d := gD2 s 0 (-W) 0
  have eq : -(2*Q)-Q = -3*Q := by ring
  have ep : 2*Q-Q = Q := by ring
  have dd := ((((a.add b).add c).add d).const_mul 4).deriv
  simp only [zero_mul,zero_add,add_zero,neg_zero,neg_neg,Real.cos_pi_div_four,
    Real.sin_pi_div_four,neg_mul,gWK2,eq,ep,Pi.add_apply] at dd
  change 2 * (iteratedDeriv (Nat.succ 1) (fun t => Energy (dot (softExp s)) (inHalf Q 0 0 t)) 0 / 2) = _
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [funext (gEnergyD s hs)]
  simp only [neg_mul]
  rw [dd]
  ring

private lemma gamma_factor {t : ℝ} (ht : 0 < t) :
    0 < (t-2) + (t+2)*Real.exp (-t) := by
  let h := fun x : ℝ => (x-1)*Real.exp x + 1
  let g := fun x : ℝ => (x-2)*Real.exp x + x + 2
  have dh (x : ℝ) : HasDerivAt h (x*Real.exp x) x := by
    convert (((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1 using 1
    ring
  have dg (x : ℝ) : HasDerivAt g (h x) x := by
    convert ((((hasDerivAt_id' x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id' x)).add_const 2 using 1
    dsimp [h];ring
  have mh : StrictMonoOn h (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (by dsimp [h];fun_prop) ?_
    intro x hx
    rw [(dh x).deriv, interior_Ici] at *
    exact mul_pos hx (Real.exp_pos _)
  have hg (x : ℝ) (hx : 0 < x) : 0 < h x := by
    have e := mh (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl)
      (show x ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr hx.le) hx
    simpa [h] using e
  have mg : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (by dsimp [g];fun_prop) ?_
    intro x hx
    rw [(dg x).deriv]
    rw [interior_Ici] at hx
    exact hg x hx
  have e : 0 < g t := by
    have u := mg (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl)
      (show t ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr ht.le) ht
    have g0 : g 0 = 0 := by norm_num [g]
    rwa [g0] at u
  have ee : Real.exp (-t)*Real.exp t = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have eq : ((t-2)+(t+2)*Real.exp (-t))*Real.exp t = g t := by
    dsimp [g]
    calc
      _ = (t-2)*Real.exp t+(t+2)*(Real.exp (-t)*Real.exp t) := by ring
      _ = _ := by rw [ee];ring
  by_contra! hh
  have u := mul_nonpos_of_nonpos_of_nonneg hh (Real.exp_pos t).le
  rw [eq] at u
  exact (not_lt_of_ge u) e

private lemma gamma_pos {s : ℝ} (hs : 0 < s) : 0 < eightGamma s := by
  rw [gEnergyD2 s hs.ne']
  let t := 4*Q*s
  have ht : 0 < t := mul_pos (mul_pos (by norm_num) gQ) hs
  have ee : Real.exp (s*(-3*Q)) = Real.exp (s*Q)*Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    unfold t
    ring
  rw [ee]
  have eq : 8*(Real.exp (s*Q)*(4*s*Q^2-2*Q) +
      Real.exp (s*Q)*Real.exp (-t)*(4*s*Q^2+2*Q)) =
      (8*Q*Real.exp (s*Q))*((t-2)+(t+2)*Real.exp (-t)) := by
    unfold t
    ring
  rw [eq]
  exact mul_pos (mul_pos (mul_pos (by norm_num) gQ) (Real.exp_pos _)) (gamma_factor ht)

end
end Sphere.Proofs.M535Gamma


namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM535 (hM125 : M125) (hM534 : M534) : M535 := by
  intro s hs
  refine ⟨M535Proof.beta_pos hs,M535Gamma.gamma_pos hs,?_,?_⟩
  · intro v hv
    rw [M535Proof.optP] at hv ⊢
    exact M535Proof.station s hs.ne' v hv
  · intro v hv hn he ho
    rw [M535Proof.optP] at hv hn he
    rw [oddCurvature,M535Proof.optP]
    exact M535Proof.oddPositive hs v hv hn he ho

end Sphere.Proofs
