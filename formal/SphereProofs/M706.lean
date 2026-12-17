import SphereTasks.Part2
import SphereTasks.Part7
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace Sphere.Proofs
open Sphere.Tasks
open Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace M706Proof

private lemma forces (hM201 : M201) (hM202 : M202) {f : ℝ → ℝ} (hf : Spectrum f) :
    ∃ g : ℝ → ℝ, (∀ x < 1, HasDerivAt f (g x) x) ∧ (∀ x < 1, 0 < g x) ∧
      MonotoneOn g (Set.Iio 1) ∧ ConvexOn ℝ (Set.Iio 1) g := by
  obtain ⟨μ, k, hp, e⟩ := (hM201 f).mp hf
  let g := deriv (Laplace μ)
  have df (x : ℝ) (hx : x < 1) : HasDerivAt f (g x) x := by
    have d : DifferentiableAt ℝ (Laplace μ) x := by
      simpa only [iteratedDeriv_zero] using (hM202 μ hp 0 x hx).1
    apply (d.hasDerivAt.const_add k).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact e t ht
  have dg (x : ℝ) (hx : x < 1) : DifferentiableAt ℝ g x := by
    simpa only [iteratedDeriv_one] using (hM202 μ hp 1 x hx).1
  have hg : StrictMonoOn g (Set.Iio 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio _)
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have h := (hM202 μ hp 2 x (interior_subset hx)).2.2
    rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  have c1 : StrictConvexOn ℝ (Set.Iio 1) g := by
    refine strictConvexOn_of_deriv2_pos (convex_Iio _)
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have h := (hM202 μ hp 3 x (interior_subset hx)).2.2
    rw [show 3 = (1+1)+1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  refine ⟨g,df,?_,hg.monotoneOn,c1.convexOn⟩
  intro x hx
  simpa only [g,iteratedDeriv_one] using (hM202 μ hp 1 x hx).2.2


private noncomputable def innerEdge (x : ℝ) := 2*x^2-1
private noncomputable def highEdge (x y : ℝ) := rimRadius x*rimRadius y-x*y
private noncomputable def lowEdge (x y : ℝ) := -rimRadius x*rimRadius y-x*y
private noncomputable def plusVel (x y : ℝ) := x*rimRadius y+y*rimRadius x
private noncomputable def diffVel (x y : ℝ) := x*rimRadius y-y*rimRadius x

private structure Level (x : ℝ) : Prop where
  pos : 0 < x
  sq : x^2 ≤ 7/10

private lemma Level.small {x : ℝ} (h : Level x) : x < 1 := by nlinarith [h.sq]

private lemma Level.rpos {x : ℝ} (h : Level x) : 0 < rimRadius x :=
  Real.sqrt_pos.2 (by linarith [h.sq])

private lemma Level.rsq {x : ℝ} (h : Level x) : rimRadius x ^ 2 = 1-x^2 :=
  Real.sq_sqrt (by linarith [h.sq])

private lemma Level.irange {x : ℝ} (h : Level x) : -1 < innerEdge x ∧ innerEdge x < 1 := by
  unfold innerEdge
  constructor <;> nlinarith [h.pos,h.sq]

private lemma Level.prange {x y : ℝ} (h : Level x) (k : Level y) :
    0 < x*y ∧ x*y < 1 :=
  ⟨mul_pos h.pos k.pos,by nlinarith [h.pos,k.pos,h.small,k.small]⟩

private lemma Level.plusPos {x y : ℝ} (h : Level x) (k : Level y) :
    0 < plusVel x y := add_pos (mul_pos h.pos k.rpos) (mul_pos k.pos h.rpos)

private lemma Level.lo {x y : ℝ} (hx : Level x) (hy : Level y) :
    -1 ≤ lowEdge x y ∧ lowEdge x y < 0 := by
  unfold lowEdge
  constructor
  · nlinarith [hx.rsq,hy.rsq,sq_nonneg (x-y),sq_nonneg (rimRadius x-rimRadius y)]
  · nlinarith [hx.rpos,hy.rpos,hx.pos,hy.pos]

private lemma radiusAnti {x y : ℝ} (hx : Level x) (hy : Level y) (e : x ≤ y) :
    rimRadius y ≤ rimRadius x := by
  nlinarith [hx.rsq,hy.rsq,hx.pos,hy.pos,hx.rpos,hy.rpos]

private lemma plusMono {x y u v : ℝ} (hx : Level x) (hy : Level y)
    (hu : Level u) (hv : Level v) (e : x ≤ u) (f : y ≤ v) (uv : u*v ≤ 2/5) :
    plusVel x y ≤ plusVel u v := by
  have sep : u^2+v^2 < 1 := by
    have z := pow_le_pow_left₀ (hu.prange hv).1.le uv 2
    rw [mul_pow] at z
    linarith [mul_nonneg (sub_nonneg.mpr hu.sq) (sub_nonneg.mpr hv.sq)]
  have pos : 0 ≤ highEdge u v := by
    unfold highEdge
    have sq : (u*v)^2 ≤ (rimRadius u*rimRadius v)^2 := by
      rw [mul_pow,mul_pow,hu.rsq,hv.rsq]
      linarith
    nlinarith [mul_pos hu.rpos hv.rpos,(hu.prange hv).1]
  have le : highEdge u v ≤ highEdge x y :=
    sub_le_sub (mul_le_mul (radiusAnti hx hu e) (radiusAnti hy hv f)
      hv.rpos.le hx.rpos.le) (mul_le_mul e f hy.pos.le hu.pos.le)
  have norm (a b : ℝ) (ha : Level a) (hb : Level b) :
      plusVel a b ^ 2 + highEdge a b ^ 2 = 1 := by
    unfold plusVel highEdge
    linear_combination (b^2 + rimRadius b ^ 2)*ha.rsq + hb.rsq
  nlinarith [norm x y hx hy,norm u v hu hv,hx.plusPos hy,hu.plusPos hv]

private lemma diffMono {x y u v : ℝ} (hx : Level x) (hy : Level y)
    (hu : Level u) (hv : Level v) (e : x ≤ u) (f : v ≤ y) :
    diffVel x y ≤ diffVel u v :=
  sub_le_sub (mul_le_mul e (radiusAnti hv hy f) hy.rpos.le hu.pos.le)
    (mul_le_mul f (radiusAnti hx hu e) hu.rpos.le hy.pos.le)

private lemma diffPos {x y : ℝ} (hx : Level x) (hy : Level y) (e : y ≤ x) :
    0 ≤ diffVel x y := by
  simpa [diffVel] using diffMono hy hy hx hy e le_rfl

private lemma lowMono {x y u v : ℝ} (hx : Level x) (hy : Level y)
    (hu : Level u) (hv : Level v) (e : x ≤ u) (f : v ≤ y) (g : y ≤ x) :
    lowEdge x y ≤ lowEdge u v := by
  have norm (a b : ℝ) (ha : Level a) (hb : Level b) :
      diffVel a b ^ 2 + lowEdge a b ^ 2 = 1 := by
    unfold diffVel lowEdge
    linear_combination (b^2 + rimRadius b ^ 2)*ha.rsq + hb.rsq
  have z := pow_le_pow_left₀ (diffPos hx hy g) (diffMono hx hy hu hv e f) 2
  nlinarith [norm x y hx hy,norm u v hu hv,(hx.lo hy).2,(hu.lo hv).2]


private noncomputable def own (x : ℝ) := -(rimRadius x)^2+x^2

private noncomputable def sector (f : ℝ → ℝ) (x y : ℝ) :=
  f (own x) + f (own y) + 2*f (highEdge x y) + 2*f (lowEdge x y)

private noncomputable def across (f : ℝ → ℝ) (a b c d : ℝ) :=
  f (a*c)+f (b*d)+f (-a*d)+f (-b*c)

private lemma innerXYZ (x y z X Y Z : ℝ) :
    ⟪xyz x y z,xyz X Y Z⟫ = X*x+Y*y+Z*z := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  rfl

private lemma rneg (x : ℝ) : rimRadius (-x) = rimRadius x := by simp [rimRadius]

set_option maxHeartbeats 1200000 in
private lemma formula (f : ℝ → ℝ) (a b c d : ℝ) :
    Energy (dot f) (signedHeights a b c d) =
      sector f a b + sector f c d + 4*across f a b c d := by
  have univ : (Finset.univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
  unfold sector across own highEdge lowEdge
  simp only [Energy,Finset.sum_filter]
  norm_num [univ,signedHeights,fourHeights,dot,innerXYZ,rneg]
  ring_nf

private lemma bounds {a b c d : ℝ} (box : heightBox a b c d)
    (h : MaxLe (signedHeights a b c d) (2/5)) :
    Level a ∧ Level b ∧ Level c ∧ Level d ∧ a*c ≤ 2/5 ∧ b*d ≤ 2/5 ∧
      highEdge a b < 1 ∧ highEdge c d < 1 := by
  obtain ⟨pa,pb,pc,pd,ha,hb,hc,hd⟩ := box
  have bound (x : ℝ) (p : 0 < x) (e : x < 1)
      (v : -rimRadius x * rimRadius x + x*x ≤ 2/5) : Level x := by
    have u : rimRadius x ^ 2 = 1-x^2 := Real.sq_sqrt (by nlinarith)
    exact ⟨p,by nlinarith⟩
  have A := h 0 1 (by decide)
  have B := h 2 3 (by decide)
  have C := h 4 5 (by decide)
  have D := h 6 7 (by decide)
  have E := h 0 4 (by decide)
  have F := h 2 6 (by decide)
  have G := h 0 2 (by decide)
  have H := h 4 6 (by decide)
  norm_num [signedHeights,fourHeights,innerXYZ,rneg] at A B C D E F G H
  refine ⟨bound a pa ha ?_,bound b pb hb ?_,bound c pc hc ?_,bound d pd hd ?_,
    ?_,?_,?_,?_⟩ <;> (try unfold highEdge) <;> linarith


private noncomputable def upV (x t : ℝ) := x+t*rimRadius x
private noncomputable def downV (x t : ℝ) := x+t*(-rimRadius x)
private noncomputable def inTerm (g : ℝ → ℝ) (x : ℝ) :=
  x*rimRadius x*g (innerEdge x)
private noncomputable def sideTerm (g : ℝ → ℝ) (x y : ℝ) :=
  diffVel x y*g (lowEdge x y)
private noncomputable def crossTerm (g : ℝ → ℝ) (a b c d : ℝ) :=
  plusVel a c*g (a*c)-plusVel b d*g (b*d)+
    diffVel a d*g (-a*d)+diffVel c b*g (-b*c)

private lemma dup (x : ℝ) : HasDerivAt (upV x) (rimRadius x) 0 := by
  simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (rimRadius x)).const_add x)
private lemma ddown (x : ℝ) : HasDerivAt (downV x) (-rimRadius x) 0 := by
  simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (-rimRadius x)).const_add x)

private lemma radiusD {x : ℝ} (h : Level x) :
    HasDerivAt rimRadius (-x/rimRadius x) x := by
  unfold rimRadius
  convert (((hasDerivAt_id' x).fun_pow 2).const_sub 1).sqrt
    (ne_of_gt (show 0 < 1-x^2 by linarith [h.sq])) using 1
  norm_num
  ring

private lemma drup {x : ℝ} (h : Level x) : HasDerivAt (fun t => rimRadius (upV x t)) (-x) 0 := by
  have e : upV x 0 = x := by simp [upV]
  have d := (show HasDerivAt rimRadius (-x/rimRadius x) (upV x 0) by
    rw [e];exact radiusD h).comp 0 (dup x)
  simpa only [div_mul_cancel₀ _ h.rpos.ne'] using! d

private lemma drdown {x : ℝ} (h : Level x) :
    HasDerivAt (fun t => rimRadius (downV x t)) x 0 := by
  have e : downV x 0 = x := by simp [downV]
  have d := (show HasDerivAt rimRadius (-x/rimRadius x) (downV x 0) by
    rw [e];exact radiusD h).comp 0 (ddown x)
  simpa only [mul_neg,div_mul_cancel₀ _ h.rpos.ne',neg_neg] using! d

private lemma chain {f g o : ℝ → ℝ} (df : ∀ t < 1, HasDerivAt f (g t) t)
    {x z : ℝ} (d : HasDerivAt o z 0) (e : o 0 = x) (h : x < 1) :
    HasDerivAt (fun t => f (o t)) (g x*z) 0 :=
  (show HasDerivAt f (g x) (o 0) by rw [e];exact df x h).comp 0 d

set_option maxHeartbeats 650000 in
private lemma sectorD {f g : ℝ → ℝ} (df : ∀ t < 1, HasDerivAt f (g t) t)
    {x y : ℝ} (hx : Level x) (hy : Level y) (hi : highEdge x y < 1) :
    HasDerivAt (fun t => sector f (upV x t) (downV y t))
      (4*(inTerm g x - inTerm g y + sideTerm g x y)) 0 := by
  have X : upV x 0 = x := by simp [upV]
  have Y : downV y 0 = y := by simp [downV]
  have a : HasDerivAt (fun t => own (upV x t)) (4*x*rimRadius x) 0 := by
    convert ((drup hx).fun_pow 2).neg.add ((dup x).fun_pow 2) using 1
    · rfl
    · norm_num [X];ring
  have b : HasDerivAt (fun t => own (downV y t)) (-4*y*rimRadius y) 0 := by
    convert ((drdown hy).fun_pow 2).neg.add ((ddown y).fun_pow 2) using 1
    · rfl
    · norm_num [Y];ring
  have c : HasDerivAt (fun t => highEdge (upV x t) (downV y t)) 0 0 := by
    convert ((drup hx).mul (drdown hy)).sub ((dup x).mul (ddown y)) using 1
    · rfl
    · rw [X,Y];ring
  have d : HasDerivAt (fun t => lowEdge (upV x t) (downV y t)) (2*diffVel x y) 0 := by
    convert ((drup hx).neg.mul (drdown hy)).sub ((dup x).mul (ddown y)) using 1
    · rfl
    · simp only [X,Y,Pi.neg_apply,diffVel];ring
  have da := chain df a (by rw [X]; unfold own innerEdge;rw [hx.rsq];ring) hx.irange.2
  have db := chain df b (by rw [Y]; unfold own innerEdge;rw [hy.rsq];ring) hy.irange.2
  have dc := chain df c (by rw [X,Y]) hi
  have dd := chain df d (by rw [X,Y]) ((hx.lo hy).2.trans (by norm_num : (0:ℝ) < 1))
  convert (((da.add db).add (dc.const_mul 2)).add (dd.const_mul 2)) using 1
  · rfl
  · unfold inTerm sideTerm;ring

private lemma acrossD {f g : ℝ → ℝ} (df : ∀ t < 1, HasDerivAt f (g t) t)
    {a b c d : ℝ} (ha : Level a) (hb : Level b) (hc : Level c) (hd : Level d) :
    HasDerivAt (fun t => across f (upV a t) (downV b t) (upV c t) (downV d t))
      (crossTerm g a b c d) 0 := by
  have A := chain df ((dup a).mul (dup c)) (by simp [upV]) (ha.prange hc).2
  have B := chain df ((ddown b).mul (ddown d)) (by simp [downV]) (hb.prange hd).2
  have C := chain df ((dup a).neg.mul (ddown d)) (by simp [upV,downV])
    (show -a*d < 1 by linarith [(ha.prange hd).1])
  have D := chain df ((ddown b).neg.mul (dup c)) (by simp [upV,downV])
    (show -b*c < 1 by linarith [(hb.prange hc).1])
  convert (((A.add B).add C).add D) using 1
  · rfl
  · simp only [upV,downV,crossTerm,plusVel,diffVel,Pi.neg_apply,zero_mul,add_zero]
    ring

private lemma derivative {f g : ℝ → ℝ} (df : ∀ t < 1, HasDerivAt f (g t) t)
    {a b c d : ℝ} (ha : Level a) (hb : Level b) (hc : Level c) (hd : Level d)
    (ab : highEdge a b < 1) (cd : highEdge c d < 1) (stat : fourStationary f a b c d) :
    inTerm g a-inTerm g b+inTerm g c-inTerm g d +
      sideTerm g a b+sideTerm g c d+crossTerm g a b c d = 0 := by
  have e := stat (rimRadius a) (-rimRadius b) (rimRadius c) (-rimRadius d)
  simp_rw [formula] at e
  have z := (((sectorD df ha hb ab).add (sectorD df hc hd cd)).add
    ((acrossD df ha hb hc hd).const_mul 4)).unique e
  linarith


private structure Shift (g : ℝ → ℝ) : Prop where
  mono : MonotoneOn g (Set.Iio 1)
  cv : ConvexOn ℝ (Set.Iio 1) g
  zero : g (-1) = 0

private lemma Shift.le {g : ℝ → ℝ} (h : Shift g) {x y : ℝ}
    (hx : x < 1) (hy : y < 1) (e : x ≤ y) : g x ≤ g y := h.mono hx hy e

private lemma Shift.pos {g : ℝ → ℝ} (h : Shift g) {t : ℝ} (a : -1 ≤ t) (b : t < 1) :
    0 ≤ g t := h.zero ▸ h.mono (by norm_num : (-1:ℝ) < 1) b a

private lemma radWeight {x y : ℝ} (hx : Level x) (hy : Level y) (xy : x ≤ y) :
    x^3*rimRadius x ≤ y^3*rimRadius y := by
  have poly (a b : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 7/10) :
      a^3*(1-a) ≤ b^3*(1-b) := by
    have h : 3*a^2 ≤ b^2+b*a+a^2 := by nlinarith
    have e : 0 ≤ (1-b)*(b^2+b*a+a^2)-a^3 := by
      linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-b by linarith),
        mul_le_mul_of_nonneg_right (show a ≤ 3*(1-b) by linarith) (sq_nonneg a)]
    linarith [mul_nonneg (sub_nonneg.mpr ab) e]
  have s : (x^3*rimRadius x)^2 ≤ (y^3*rimRadius y)^2 := by
    rw [mul_pow,mul_pow,hx.rsq,hy.rsq]
    convert poly _ _ (sq_nonneg _) (pow_le_pow_left₀ hx.pos.le xy 2) hy.sq using 1 <;> ring
  exact le_of_sq_le_sq s (mul_nonneg (pow_nonneg hy.pos.le _) hy.rpos.le)

private lemma inMono {g : ℝ → ℝ} (h : Shift g)
    {x y : ℝ} (hx : Level x) (hy : Level y) (xy : x ≤ y) :
    inTerm g x ≤ inTerm g y := by
  have e : innerEdge x ≤ innerEdge y := by unfold innerEdge;nlinarith [hx.pos]
  have sec := h.cv.secant_mono (a := -1) (x := innerEdge x) (y := innerEdge y) (by norm_num : (-1:ℝ) < 1) hx.irange.2 hy.irange.2
    hx.irange.1.ne' hy.irange.1.ne' e
  rw [h.zero,sub_zero,sub_zero] at sec
  have mul := mul_le_mul (radWeight hx hy xy) sec
    (div_nonneg (h.pos hx.irange.1.le hx.irange.2) (sub_nonneg.mpr hx.irange.1.le))
    (mul_nonneg (pow_nonneg hy.pos.le _) hy.rpos.le)
  have id (u : ℝ) (hu : Level u) :
      u^3*rimRadius u*(g (innerEdge u)/(innerEdge u - -1)) = inTerm g u/2 := by
    rw [show innerEdge u - -1 = 2*u^2 by unfold innerEdge;ring]
    unfold inTerm
    have p := hu.pos
    field_simp
  rw [id _ hx,id _ hy] at mul
  linarith

private lemma sidePos {g : ℝ → ℝ} (h : Shift g)
    {x y : ℝ} (hx : Level x) (hy : Level y) (e : y ≤ x) :
    0 ≤ sideTerm g x y :=
  mul_nonneg (diffPos hx hy e) (h.pos (hx.lo hy).1 ((hx.lo hy).2.trans (by norm_num)))

private lemma sideCompare {g : ℝ → ℝ} (h : Shift g)
    {a b c d : ℝ} (ha : Level a) (hb : Level b) (hc : Level c) (hd : Level d)
    (cd : c ≤ d) (da : d ≤ a) (bc : b ≤ c) :
    0 ≤ sideTerm g a b + sideTerm g c d := by
  have e : sideTerm g c d = -sideTerm g d c := by
    unfold sideTerm diffVel
    rw [show lowEdge c d = lowEdge d c by unfold lowEdge;ring]
    ring
  rw [e,← sub_eq_add_neg]
  exact sub_nonneg.mpr (mul_le_mul (diffMono hd hc ha hb da bc)
    (h.le ((hd.lo hc).2.trans (by norm_num)) ((ha.lo hb).2.trans (by norm_num))
      (lowMono hd hc ha hb da bc cd))
    (h.pos (hd.lo hc).1 ((hd.lo hc).2.trans (by norm_num)))
    (diffPos ha hb (bc.trans (cd.trans da))))


/-- A rightward interval at least as long yields at least as large
an increment of a nondecreasing convex force. -/
private lemma increments {g : ℝ → ℝ} (h : Shift g)
    {x y z w : ℝ} (xz : x < z) (yz : y < z) (zw : z ≤ w) (hw : w < 1)
    (len : y-x ≤ w-z) : g y-g x ≤ g w-g z := by
  have hz := zw.trans_lt hw
  have hy := yz.trans hz
  have hx := xz.trans hz
  by_cases yx : y ≤ x
  · exact (sub_nonpos.mpr (h.le hy hx yx)).trans (sub_nonneg.mpr (h.le hz hw zw))
  have xy := lt_of_not_ge yx
  have zw' := sub_pos.mp ((sub_pos.mpr xy).trans_le len)
  have xw := xz.trans zw'
  have a := h.cv.secant_mono_aux2 (x := x) (y := y) (z := w) hx hw xy (yz.trans_le zw)
  have b := h.cv.secant_mono_aux3 (x := x) (y := z) (z := w) hx hw xz zw'
  have le := (div_le_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr zw')).mp (a.trans b)
  exact le_of_mul_le_mul_right (le.trans
    (mul_le_mul_of_nonneg_left len (sub_nonneg.mpr (h.le hz hw zw)))) (sub_pos.mpr zw')

private lemma crossEasy {g : ℝ → ℝ} (h : Shift g)
    {a b c d : ℝ} (ha : Level a) (hb : Level b) (hc : Level c) (hd : Level d)
    (p : plusVel b d ≤ plusVel a c) (q : b*d ≤ a*c) (da : d ≤ a) (bc : b ≤ c) :
    0 ≤ crossTerm g a b c d := by
  refine add_nonneg (add_nonneg (sub_nonneg.mpr ?_) ?_) ?_
  · exact mul_le_mul p (h.le (hb.prange hd).2 (ha.prange hc).2 q)
      (h.pos (by linarith [(hb.prange hd).1]) (hb.prange hd).2) (ha.plusPos hc).le
  · exact mul_nonneg (diffPos ha hd da)
      (h.pos (by linarith [(ha.prange hd).2]) (by linarith [(ha.prange hd).1]))
  · exact mul_nonneg (diffPos hc hb bc)
      (h.pos (by linarith [(hb.prange hc).2]) (by linarith [(hb.prange hc).1]))

private lemma crossHard {g : ℝ → ℝ} (h : Shift g)
    {a b c d : ℝ} (ha : Level a) (hb : Level b) (hc : Level c) (hd : Level d)
    (p : plusVel b d ≤ plusVel a c) (q : b*d ≤ a*c) (ba : b ≤ a) (dc : d ≤ c)
    (ad : a ≤ d) : 0 ≤ crossTerm g a b c d := by
  have i := increments h (by linarith [(hb.prange hc).1,(hb.prange hd).1] : -b*c < b*d)
    (by linarith [(ha.prange hd).1,(hb.prange hd).1] : -a*d < b*d)
    q (ha.prange hc).2 (by nlinarith [hc.pos,hd.pos])
  have v := diffPos hd ha ad
  have vp : diffVel d a ≤ plusVel b d := by
    have t := diffMono hd ha hd hb le_rfl ba
    exact t.trans (by unfold diffVel plusVel;nlinarith [hb.pos,hd.rpos])
  have w := diffMono hd ha hc hb dc ba
  have l1 := mul_le_mul_of_nonneg_right p
    (h.pos (by linarith [(ha.prange hc).1]) (ha.prange hc).2)
  have l2 := mul_le_mul_of_nonneg_right vp (sub_nonneg.mpr
    (h.le (hb.prange hd).2 (ha.prange hc).2 q))
  have l3 := mul_le_mul_of_nonneg_left i v
  have l4 := mul_le_mul_of_nonneg_right w (h.pos
    (show -1 ≤ -b*c by linarith [(hb.prange hc).2]) (by linarith [(hb.prange hc).1]))
  unfold crossTerm
  rw [show diffVel a d = -diffVel d a by unfold diffVel;ring]
  linarith only [l1,l2,l3,l4]

private lemma crossSame {g : ℝ → ℝ} (h : Shift g)
    {a b c d : ℝ} (ha : Level a) (hb : Level b) (hc : Level c) (hd : Level d)
    (ac : a*c ≤ 2/5) (ba : b ≤ a) (dc : d ≤ c) : 0 ≤ crossTerm g a b c d := by
  have p := plusMono hb hd ha hc ba dc ac
  have q := mul_le_mul ba dc hd.pos.le ha.pos.le
  rcases le_total d a with da | ad
  · rcases le_total b c with bc | cb
    · exact crossEasy h ha hb hc hd p q da bc
    · have t := crossHard h hc hd ha hb (by
        unfold plusVel at p ⊢;linarith) (by linarith) dc ba cb
      rw [show crossTerm g a b c d = crossTerm g c d a b by
        unfold crossTerm plusVel
        simp only [neg_mul,mul_comm c a,mul_comm d b,mul_comm d a,mul_comm c b]
        ring]
      exact t
  · exact crossHard h ha hb hc hd p q ba dc ad


private lemma shiftForce {g : ℝ → ℝ} (gm : MonotoneOn g (Set.Iio 1))
    (gc : ConvexOn ℝ (Set.Iio 1) g) : Shift (fun t => g t - g (-1)) := by
  refine ⟨fun _ hx _ hy e => sub_le_sub (gm hx hy e) le_rfl,⟨gc.1,?_⟩,sub_self _⟩
  intro x hx y hy a b ha hb hab
  have t := gc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at t ⊢
  linarith [congrArg (fun z => z * g (-1)) hab]

private lemma sumPos {g : ℝ → ℝ} (h : Shift g)
    {a b c d : ℝ} (ha : Level a) (hb : Level b) (hc : Level c) (hd : Level d)
    (ac : a*c ≤ 2/5)
    (cases : (b ≤ a ∧ d ≤ c) ∨ (b ≤ a ∧ c ≤ d ∧ d ≤ a ∧ b ≤ c)) :
    0 ≤ inTerm g a-inTerm g b+inTerm g c-inTerm g d +
      sideTerm g a b+sideTerm g c d+crossTerm g a b c d := by
  rcases cases with ⟨ba,dc⟩|⟨_,cd,da,bc⟩
  · linarith only [inMono h hb ha ba,inMono h hd hc dc,sidePos h ha hb ba,
      sidePos h hc hd dc,crossSame h ha hb hc hd ac ba dc]
  · have p := plusMono hd hb ha hc da bc ac
    rw [show plusVel d b = plusVel b d by unfold plusVel;ring] at p
    have q := mul_le_mul da bc hb.pos.le ha.pos.le
    rw [mul_comm d b] at q
    linarith only [inMono h hd ha da,inMono h hb hc bc,sideCompare h ha hb hc hd cd da bc,
      crossEasy h ha hb hc hd p q da bc]

end M706Proof

open M706Proof

theorem verifiedM706 (hM701 : M701) (hM202 : M202) (hM201 : M201) : M706 := by
  intro f a b c d hf box mx net ord stat
  obtain ⟨ha,hb,hc,hd,ac,_,ab,cd⟩ := bounds box mx
  obtain ⟨g,df,gp,gm,gc⟩ := forces hM201 hM202 hf
  have eq := derivative df ha hb hc hd ab cd stat
  have nn := sumPos (shiftForce gm gc) ha hb hc hd ac ord
  have pos := mul_pos (mul_pos (gp (-1) (by norm_num)) net)
    (add_pos (add_pos (add_pos ha.rpos hb.rpos) hc.rpos) hd.rpos)
  unfold inTerm sideTerm crossTerm plusVel diffVel at nn eq
  linarith only [eq,nn,pos]

end Sphere.Proofs
