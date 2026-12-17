import SphereTasks.Part2
import SphereTasks.Part4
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
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.NthRewrite

namespace Sphere.Proofs
open Sphere.Tasks
open Set Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace M458Proof

abbrev Triple := Fin 3 → ℝ

private structure Side (u : Triple) : Prop where
  pos : ∀ i, 0 < u i
  sum : ∑ i,u i = 1

private noncomputable def point (u : Triple) (s a b : ℝ) : E :=
  xyz (a*Real.sqrt (u 0)) (b*Real.sqrt (u 1)) (a*b*s*Real.sqrt (u 2))

private noncomputable def tetra (u : Triple) (s : ℝ) : Points 4 :=
  ![point u s 1 1,point u s 1 (-1),point u s (-1) 1,point u s (-1) (-1)]

private noncomputable def two (u v : Triple) (s t : ℝ) : Points 8 :=
  ![tetra u s 0,tetra u s 1,tetra u s 2,tetra u s 3,
    tetra v t 0,tetra v t 1,tetra v t 2,tetra v t 3]

private lemma sg_mul {a b : ℝ} (ha : Sign a) (hb : Sign b) : Sign (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [Sign]

private lemma sg_sq {a : ℝ} (ha : Sign a) : a^2 = 1 := by
  rcases ha with rfl|rfl <;> norm_num

private lemma point_mem {u : Triple} {s a b : ℝ} (hs : Sign s) (ha : Sign a) (hb : Sign b) :
    point u s a b ∈ signedGroup u s := by
  refine ⟨![a,b,a*b*s],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact sg_mul (sg_mul ha hb) hs
  · rw [Fin.prod_univ_three]
    change a*b*(a*b*s) = s
    rw [← mul_assoc,← sq,sg_sq (sg_mul ha hb),one_mul]
  · intro i;fin_cases i <;> rfl

private lemma as_point {u : Triple} {s : ℝ} {p : E} (h : p ∈ signedGroup u s) :
    ∃ a b, Sign a ∧ Sign b ∧ p = point u s a b := by
  obtain ⟨e,he,rfl,hp⟩ := h
  refine ⟨e 0,e 1,he _,he _,?_⟩
  have eq : e 0 * e 1 * (∏ i,e i) = e 2 := by
    rw [Fin.prod_univ_three,← mul_assoc,← sq,sg_sq (sg_mul (he _) (he _)),one_mul]
  ext i
  rw [hp]
  fin_cases i
  · rfl
  · rfl
  · exact congrArg (fun a => a * Real.sqrt (u 2)) eq.symm

private lemma tetra_range (u : Triple) {s : ℝ} (hs : Sign s) :
    range (tetra u s) = signedGroup u s := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact point_mem hs (Or.inl rfl) (Or.inl rfl)
    · exact point_mem hs (Or.inl rfl) (Or.inr rfl)
    · exact point_mem hs (Or.inr rfl) (Or.inl rfl)
    · exact point_mem hs (Or.inr rfl) (Or.inr rfl)
  · intro h
    obtain ⟨a,b,ha,hb,rfl⟩ := as_point h
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

private lemma two_range (u v : Triple) {s t : ℝ} (hs : Sign s) (ht : Sign t) :
    range (two u v s t) = signedGroup u s ∪ signedGroup v t := by
  rw [← tetra_range _ hs,← tetra_range _ ht]
  ext p
  simp only [Set.mem_union,Set.mem_range,Fin.exists_fin_succ]
  simp [two, or_assoc]

private lemma tetra_inj {u : Triple} (hu : Side u) (s : ℝ) :
    Function.Injective (tetra u s) := by
  intro i j eq
  have p := Real.sqrt_pos.mpr (hu.pos 0)
  have q := Real.sqrt_pos.mpr (hu.pos 1)
  have a := congrArg (fun z : E => z 0) eq
  have b := congrArg (fun z : E => z 1) eq
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [tetra,point,xyz] at a b;linarith)

private lemma same {u v : Triple} {s t : ℝ} {p : E}
    (hu : Side u) (hv : Side v) (h : p ∈ signedGroup u s) (k : p ∈ signedGroup v t) :
    u = v ∧ s = t := by
  obtain ⟨e,he,rfl,a⟩ := h
  obtain ⟨f,hf,rfl,b⟩ := k
  have w : u = v := by
    funext i
    have sq := congrArg (fun x : ℝ => x^2) ((a i).symm.trans (b i))
    simpa only [mul_pow,sg_sq (he i),sg_sq (hf i),Real.sq_sqrt (hu.pos i).le,
      Real.sq_sqrt (hv.pos i).le,one_mul] using sq
  subst v
  have : e = f := funext fun i => mul_right_cancel₀
    (Real.sqrt_pos.mpr (hu.pos i)).ne' ((a i).symm.trans (b i))
  rw [this]
  exact ⟨rfl,rfl⟩


private lemma action {X : Points 8} (hg : D2 ⊆ FullGroup X)
    {p : E} (hp : p ∈ range X) {a b : ℝ} (ha : Sign a) (hb : Sign b) :
    xyz (a*p 0) (b*p 1) (a*b*p 2) ∈ range X := by
  have stay (j : Fin 2) (s : ℝ) (h : Sign s) :
      turn (j.val * Real.pi) s s p ∈ range X := by
    have pres := (hg (show turn (j.val * Real.pi) s s ∈ D2 from ⟨j,s,h,rfl⟩)).2
    rw [← pres]
    exact ⟨p,hp,rfl⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · simpa [turn] using stay 0 1 (Or.inl rfl)
  · simpa [turn] using stay 0 (-1) (Or.inr rfl)
  · simpa [turn] using stay 1 (-1) (Or.inr rfl)
  · simpa [turn] using stay 1 1 (Or.inl rfl)

private lemma classify {X : Points 8} (h : Configuration X) (neg : ¬ hasOpposite X)
    (hg : D2 ⊆ FullGroup X) {p : E} (hp : p ∈ range X) :
    ∃ u s, Side u ∧ Sign s ∧ p ∈ signedGroup u s ∧ signedGroup u s ⊆ range X := by
  have bad : -p ∉ range X := by
    intro hn
    obtain ⟨i,rfl⟩ := hp
    obtain ⟨j,hj⟩ := hn
    have hn : j ≠ i := by
      rintro rfl
      have eq : X j = 0 := by
        ext l
        have e := congrArg (fun p : E => p l) hj
        change X j l = - X j l at e
        change X j l = 0
        linarith
      have norm := h.2 j
      rw [eq,norm_zero] at norm
      exact zero_ne_one norm
    exact neg ⟨j,i,hn,hj⟩
  have nz (i) : p i ≠ 0 := by
    intro e
    apply bad
    fin_cases i
    · change p 0 = 0 at e
      have eq : -p = xyz (1*p 0) (-1*p 1) (1 * -1*p 2) := by
        ext j;fin_cases j <;> simp [xyz,e]
      rw [eq]; exact action hg hp (Or.inl rfl) (Or.inr rfl)
    · change p 1 = 0 at e
      have eq : -p = xyz (-1*p 0) (1*p 1) (-1 * 1*p 2) := by
        ext j;fin_cases j <;> simp [xyz,e]
      rw [eq]; exact action hg hp (Or.inr rfl) (Or.inl rfl)
    · change p 2 = 0 at e
      have eq : -p = xyz (-1*p 0) (-1*p 1) (-1 * -1*p 2) := by
        ext j;fin_cases j <;> simp [xyz,e]
      rw [eq]; exact action hg hp (Or.inr rfl) (Or.inr rfl)
  let u := fun i => (p i)^2
  have side : Side u := by
    refine ⟨fun i => sq_pos_of_ne_zero (nz i),?_⟩
    have norm : ⟪p,p⟫ = 1 := by
      obtain ⟨i,rfl⟩ := hp
      rw [real_inner_self_eq_norm_sq,h.2,one_pow]
    rw [PiLp.inner_apply] at norm
    simpa [u,RCLike.inner_apply,sq] using norm
  have rep (i) : ∃ e : ℝ, Sign e ∧ p i = e*Real.sqrt (u i) := by
    unfold u
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 (p i) with a|a
    · exact ⟨1,Or.inl rfl,by simp [abs_of_nonneg a]⟩
    · exact ⟨-1,Or.inr rfl,by simp [abs_of_nonpos a]⟩
  choose e he rep using rep
  let s := ∏ i,e i
  have hs : Sign s := by
    unfold s; rw [Fin.prod_univ_three]
    exact sg_mul (sg_mul (he _) (he _)) (he _)
  have mem : p ∈ signedGroup u s := ⟨e,he,rfl,rep⟩
  refine ⟨u,s,side,hs,mem,?_⟩
  obtain ⟨a,b,ha,hb,pe⟩ := as_point mem
  have hp' : point u s a b ∈ range X := pe ▸ hp
  intro q hq
  obtain ⟨c,d,hc,hd,rfl⟩ := as_point hq
  have reach := action hg hp' (sg_mul hc ha) (sg_mul hd hb)
  convert reach using 1
  unfold point
  ext i;fin_cases i <;> simp [xyz] <;>
    (rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> ring)


private lemma card4 {u : Triple} {s : ℝ} (hu : Side u) (hs : Sign s) :
    (signedGroup u s).ncard = 4 := by
  rw [← tetra_range u hs,Set.ncard_range_of_injective (tetra_inj hu s)]
  simp

private lemma card8 {u v : Triple} {s t : ℝ} (hu : Side u) (hv : Side v) (hs : Sign s)
    (ht : Sign t) (ne : u = v → s ≠ t) :
    (signedGroup u s ∪ signedGroup v t).ncard = 8 := by
  have ds : Disjoint (signedGroup u s) (signedGroup v t) := by
    exact Set.disjoint_left.mpr fun _ a b => ne (same hu hv a b).1 (same hu hv a b).2
  rw [Set.ncard_union_eq ds (by rw [← tetra_range _ hs]; exact Set.finite_range _)
    (by rw [← tetra_range _ ht]; exact Set.finite_range _),card4 hu hs,card4 hv ht]

private lemma unit {u : Triple} {s : ℝ} {p : E} (hu : Side u)
    (hp : p ∈ signedGroup u s) : ‖p‖ = 1 := by
  obtain ⟨e,he,_,rep⟩ := hp
  have t : ‖p‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,← hu.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply,conj_trivial,rep,← sq,mul_pow,sg_sq (he _),
      Real.sq_sqrt (hu.pos i).le,one_mul]
  nlinarith [norm_nonneg p]

private lemma config {u v : Triple} {s t : ℝ} (hu : Side u) (hv : Side v) (hs : Sign s)
    (ht : Sign t) (ne : u = v → s ≠ t) : Configuration (two u v s t) := by
  classical
  constructor
  · have e : (Finset.univ.image (two u v s t)).card = (Finset.univ : Finset (Fin 8)).card := by
      rw [← Set.ncard_coe_finset,Finset.coe_image,Finset.coe_univ,Set.image_univ,
        two_range u v hs ht,card8 hu hv hs ht ne,Finset.card_univ,Fintype.card_fin]
    exact fun i j h => (Finset.card_image_iff.mp e) (Finset.mem_univ i) (Finset.mem_univ j) h
  · intro i
    have m : two u v s t i ∈ range (two u v s t) := ⟨i,rfl⟩
    rw [two_range u v hs ht] at m
    exact m.elim (unit hu) (unit hv)

private lemma split_two {X : Points 8} (h : Configuration X) (neg : ¬ hasOpposite X)
    (hg : D2 ⊆ FullGroup X) :
    ∃ u v s t, Side u ∧ Side v ∧ Sign s ∧ Sign t ∧ (u = v → s ≠ t) ∧
      range X = signedGroup u s ∪ signedGroup v t := by
  obtain ⟨u,s,hu,hs,_,sub⟩ := classify h neg hg (show X 0 ∈ range X from ⟨0,rfl⟩)
  have card : (range X).ncard = 8 := by rw [Set.ncard_range_of_injective h.1];simp
  obtain ⟨p,hp,hp'⟩ : ∃ p ∈ range X, p ∉ signedGroup u s := by
    by_contra! bad
    have e := (Set.Subset.antisymm bad sub)
    have f := card4 hu hs
    rw [← e,card] at f
    omega
  obtain ⟨v,t,hv,ht,hv',sub'⟩ := classify h neg hg hp
  have ne : u = v → s ≠ t := by
    rintro rfl rfl
    exact hp' hv'
  refine ⟨u,v,s,t,hu,hv,hs,ht,ne,Eq.symm ?_⟩
  exact Set.eq_of_subset_of_ncard_le (union_subset sub sub')
    (by rw [card,card8 hu hv hs ht ne])


private noncomputable def rr (u v : Triple) (i : Fin 3) :=
  Real.sqrt (u i)*Real.sqrt (v i)

private noncomputable def selfE (f : ℝ → ℝ) (u : Triple) :=
  2 * ∑ i, f (2*u i-1)

private noncomputable def symmE (f : ℝ → ℝ) (z x : ℝ) := f (z+x)+f (z-x)

private noncomputable def crossE (f : ℝ → ℝ) (x y z : ℝ) :=
  symmE f z (x+y) + symmE f (-z) (x-y)

private noncomputable def model (f : ℝ → ℝ) (u v : Triple) (d : ℝ) :=
  selfE f u+selfE f v+4*crossE f (rr u v 0) (rr u v 1) (d*rr u v 2)

private lemma dotP (u v : Triple) (s t a b c d : ℝ) :
    ⟪point u s a b,point v t c d⟫ =
      a*c*rr u v 0+b*d*rr u v 1+a*b*c*d*(s*t)*rr u v 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [point,xyz,rr,RCLike.inner_apply]
  ring

private lemma rr_self {u : Triple} (h : Side u) (i : Fin 3) : rr u u i = u i :=
  Real.mul_self_sqrt (h.pos i).le

private lemma self_terms (f : ℝ → ℝ) {u : Triple} (h : Side u) :
    selfE f u = 2*(f (u 0-u 1-u 2)+f (-u 0+u 1-u 2)+f (-u 0-u 1+u 2)) := by
  have z := h.sum
  rw [Fin.sum_univ_three] at z
  unfold selfE
  rw [Fin.sum_univ_three,show 2*u 0-1=u 0-u 1-u 2 by linarith,
    show 2*u 1-1= -u 0+u 1-u 2 by linarith,show 2*u 2-1= -u 0-u 1+u 2 by linarith]

set_option maxHeartbeats 1400000 in
private lemma eval (f : ℝ → ℝ) {u v : Triple} {s t : ℝ} (hu : Side u) (hv : Side v)
    (hs : Sign s) (ht : Sign t) :
    Energy (dot f) (two u v s t) = model f u v (s*t) := by
  have univ : (Finset.univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
  unfold model crossE symmE
  rw [self_terms f hu,self_terms f hv]
  simp only [Energy,Finset.sum_filter]
  norm_num [univ,two,tetra,dot,dotP,rr_self hu,rr_self hv,show s*s=1 by
    rw [← sq,sg_sq hs],show t*t=1 by rw [← sq,sg_sq ht]]
  ring_nf

private lemma full_sum {n : ℕ} (X : Points n) (f : ℝ → ℝ) :
    2*Energy (dot f) X+(∑ i,f ⟪X i,X i⟫) = ∑ i,∑ j,f ⟪X i,X j⟫ := by
  let A := fun (i j : Fin n) => if i < j then f ⟪X i,X j⟫ else 0
  have e : Energy (dot f) X = ∑ i,∑ j,A i j := by simp only [Energy,Finset.sum_filter,dot,A]
  have d : (∑ i,f ⟪X i,X i⟫) =
      ∑ i,∑ j, if i = j then f ⟪X i,X j⟫ else 0 := by simp
  rw [two_mul,e,d]
  have t : (∑ i,∑ j,A i j) = ∑ i,∑ j,A j i := Finset.sum_comm
  nth_rw 2 [t]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [A,h,h.not_gt,h.ne]
  · simp [A]
  · simp [A,h,h.not_gt,h.ne',real_inner_comm (X i) (X j)]

private lemma transport {X Y : Points 8} (hx : Configuration X) (Q : O)
    (sub : range (fun i => Q (X i)) ⊆ range Y) (f : ℝ → ℝ) :
    Energy (dot f) X = Energy (dot f) Y := by
  choose σ e using fun i => (show ∃ j,Y j = Q (X i) from sub ⟨i,rfl⟩)
  have inj : Function.Injective σ := fun _ _ h => hx.1 (Q.injective
    ((e _).symm.trans ((congrArg Y h).trans (e _))))
  let p := Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  have ip (i j) : ⟪X i,X j⟫ = ⟪Y (p i),Y (p j)⟫ := by
    change _ = ⟪Y (σ i),Y (σ j)⟫
    rw [e,e,Q.inner_map_map]
  have diag := p.sum_comp fun i => f ⟪Y i,Y i⟫
  have both := p.sum_comp fun i => ∑ j,f ⟪Y i,Y j⟫
  have t := full_sum X f
  simp_rw [ip] at t
  rw [diag] at t
  have r (i) := p.sum_comp fun j => f ⟪Y (p i),Y j⟫
  simp_rw [r] at t
  rw [both] at t
  linarith [full_sum Y f]

private lemma chord_eq {V : ℝ → ℝ} {X : Points 8} (h : Configuration X) :
    Energy (chord V) X = Energy (dot (fun t => V (2-2*t))) X := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold chord dot
  rw [norm_sub_sq_real,h.2,h.2]
  congr 1
  ring


private lemma forces (hM201 : M201) (hM202 : M202) {f : ℝ → ℝ} (hf : Spectrum f) :
    ∃ g : ℝ → ℝ, (∀ x < 1, HasDerivAt f (g x) x) ∧ StrictMonoOn g (Iio 1) ∧
      (∀ x < 1, HasDerivAt g (deriv g x) x) ∧ StrictMonoOn (deriv g) (Iio 1) := by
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
  have ddg (x : ℝ) (hx : x < 1) : DifferentiableAt ℝ (deriv g) x := by
    simpa only [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] using
      (hM202 μ hp 2 x hx).1
  have hg : StrictMonoOn g (Set.Iio 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio _)
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have h := (hM202 μ hp 2 x (interior_subset hx)).2.2
    rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  refine ⟨g,df,hg,fun x hx => (dg _ hx).hasDerivAt,?_⟩
  refine strictMonoOn_of_deriv_pos (convex_Iio _)
    (fun x hx => (ddg x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h := (hM202 μ hp 3 x (interior_subset hx)).2.2
  rw [show 3 = (1+1)+1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h
  exact h

private lemma symmD {f g : ℝ → ℝ} {z x b : ℝ}
    (df : ∀ t < b,HasDerivAt f (g t) t) (hp : z+x < b) (hn : z-x < b) :
    HasDerivAt (symmE f z) (g (z+x)-g (z-x)) x := by
  have i := hasDerivAt_id' x
  convert ((df _ hp).comp x (i.const_add z)).add ((df _ hn).comp x (i.const_sub z)) using 1
  · rfl
  · ring

private lemma symmStrict {f g : ℝ → ℝ} {z x y b : ℝ}
    (df : ∀ t < b,HasDerivAt f (g t) t) (hg : StrictMonoOn g (Iio b))
    (hp : z+y < b) (hn : z-y < b) (lt : x^2 < y^2) :
    symmE f z x < symmE f z y := by
  have h (t : ℝ) : symmE f z |t| = symmE f z t := by
    rcases le_total 0 t with hi|hi
    · rw [abs_of_nonneg hi]
    · simp [symmE,abs_of_nonpos hi,sub_eq_add_neg,add_comm]
  have ab : |x| < |y| := by nlinarith [sq_abs x,sq_abs y,abs_nonneg x,abs_nonneg y]
  have yb : z+|y| < b := by
    rcases le_total 0 y with e|e
    · rwa [abs_of_nonneg e]
    · rwa [abs_of_nonpos e,← sub_eq_add_neg]
  have der (t : ℝ) (ht : t ∈ Icc |x| |y|) :
      HasDerivAt (symmE f z) (g (z+t)-g (z-t)) t :=
    symmD df (by linarith [ht.2]) (by linarith [abs_nonneg x,abs_nonneg y,ht.1])
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope (symmE f z) (fun t => g (z+t)-g (z-t))
    ab (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Ioo_subset_Icc_self ht))
  have p := (abs_nonneg x).trans_lt hu.1
  have ub : z+u < b := by linarith [hu.2]
  have lt' : g (z-u) < g (z+u) :=
    hg (show z-u < b by linarith) ub (show z-u < z+u by linarith)
  rw [h,h] at eq
  have a := (lt_div_iff₀ (sub_pos.mpr ab)).mp ((sub_pos.mpr lt').trans_eq eq)
  linarith

private lemma parity {f g : ℝ → ℝ}
    (df : ∀ t < 1,HasDerivAt f (g t) t)
    (dg : ∀ t < 1,HasDerivAt g (deriv g t) t)
    (hg : StrictMonoOn (deriv g) (Iio 1)) {x y z : ℝ}
    (px : 0 < x) (py : 0 < y) (pz : 0 < z) (xyz : x+y+z < 1) :
    crossE f x y (-z) < crossE f x y z := by
  let H := fun t => f (t+z)-f (t-z)
  let G := fun t => g (t+z)-g (t-z)
  have dh (t : ℝ) (ht : t < 1-z) : HasDerivAt H (G t) t := by
    have i := hasDerivAt_id' t
    convert ((df (t+z) (by linarith)).comp t (i.add_const z)).sub
      ((df (t-z) (by linarith)).comp t (i.sub_const z)) using 1
    · rfl
    · unfold G;ring
  have L (t : ℝ) (ht : t < 1-z) :
      HasDerivAt G (deriv g (t+z)-deriv g (t-z)) t := by
    have i := hasDerivAt_id' t
    convert ((dg (t+z) (by linarith)).comp t (i.add_const z)).sub
      ((dg (t-z) (by linarith)).comp t (i.sub_const z)) using 1
    · rfl
    · ring
  have mono : StrictMonoOn G (Iio (1-z)) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio _)
      (fun x hx => (L x hx).continuousAt.continuousWithinAt) ?_
    intro t ht
    have lt : t < 1-z := interior_subset ht
    rw [(L t lt).deriv]
    exact sub_pos.mpr (hg (show t-z < 1 by linarith) (show t+z < 1 by linarith)
      (show t-z < t+z by linarith))
  have e := symmStrict (z := 0) (x := x-y) (y := x+y) dh mono
    (by linarith) (by linarith) (by nlinarith)
  unfold crossE symmE
  unfold symmE H at e
  ring_nf at e ⊢
  linarith


private lemma strictDot {X : Points 8} (h : Configuration X) {i j : Fin 8} (ne : i ≠ j) :
    ⟪X i,X j⟫ < 1 := by
  have lt := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (h.1.ne ne)))
  rw [norm_sub_sq_real,h.2,h.2] at lt
  linarith

private lemma rr_pos {u v : Triple} (hu : Side u) (hv : Side v) (i : Fin 3) :
    0 < rr u v i :=
  mul_pos (Real.sqrt_pos.2 (hu.pos i)) (Real.sqrt_pos.2 (hv.pos i))

private lemma upper {u v : Triple} {s t : ℝ} (hu : Side u) (hv : Side v) (hs : Sign s)
    (ht : Sign t) (ne : u = v → s ≠ t) (e : s*t = 1) :
    rr u v 0 + rr u v 1 + rr u v 2 < 1 := by
  have b := strictDot (config hu hv hs ht ne) (by decide : (0 : Fin 8) ≠ 4)
  change ⟪point u s 1 1,point v t 1 1⟫ < 1 at b
  simpa only [dotP,e,one_mul] using b

private lemma minus_config {u v : Triple} (hu : Side u) (hv : Side v) :
    Configuration (two u v 1 (-1)) :=
  config hu hv (Or.inl rfl) (Or.inr rfl) (fun _ => by norm_num)

private lemma arguments {u v : Triple} (hu : Side u) (hv : Side v) :
    let x := rr u v 0
    let y := rr u v 1
    let z := rr u v 2;
    -z+(x+y) < 1 ∧ -z-(x+y) < 1 ∧ z+(x-y) < 1 ∧ z-(x-y) < 1 := by
  have h := minus_config hu hv
  have a := strictDot h (by decide : (0:Fin 8) ≠ 4)
  have b := strictDot h (by decide : (0:Fin 8) ≠ 7)
  have c := strictDot h (by decide : (0:Fin 8) ≠ 5)
  have d := strictDot h (by decide : (0:Fin 8) ≠ 6)
  norm_num [two,tetra,dotP] at a b c d
  dsimp
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private def optimal (f : ℝ → ℝ) (u v : Triple) : Prop :=
  ∀ U V, Side U → Side V → model f u v (-1) ≤ model f U V (-1)

private lemma model_symm (f : ℝ → ℝ) (u v : Triple) :
    model f u v (-1) = model f v u (-1) := by
  have h : rr u v = rr v u := by funext i;unfold rr;ring
  unfold model;rw [h,add_comm (selfE f u)]

private lemma optimal.flip {f : ℝ → ℝ} {u v : Triple} (h : optimal f u v) :
    optimal f v u := by
  intro U V p q
  rw [model_symm f v u]
  exact h U V p q

private lemma sign_neg {f g : ℝ → ℝ} {u v : Triple} {s t : ℝ}
    (df : ∀ x < 1, HasDerivAt f (g x) x)
    (dg : ∀ x < 1, HasDerivAt g (deriv g x) x)
    (hg : StrictMonoOn (deriv g) (Iio 1)) (hu : Side u) (hv : Side v)
    (hs : Sign s) (ht : Sign t) (ne : u = v → s ≠ t)
    (min : model f u v (s*t) ≤ model f u v (-1)) : s*t = -1 := by
  rcases sg_mul hs ht with e|e
  · have q := parity df dg hg (rr_pos hu hv 0) (rr_pos hu hv 1)
      (rr_pos hu hv 2) (upper hu hv hs ht ne e)
    unfold model at min
    rw [e,one_mul,neg_one_mul] at min
    linarith
  · exact e

private lemma decompose (hM437 : M437) {X : Points 8} (real : Realizable X)
    (group : containsD2 X) :
    ∃ (f : ℝ → ℝ) (u v : Triple) (s t : ℝ) (Q : O),
      Spectrum f ∧ Side u ∧ Side v ∧ Sign s ∧ Sign t ∧ (u = v → s ≠ t) ∧
      range (fun i => Q (X i)) = signedGroup u s ∪ signedGroup v t ∧
      ∀ U V, Side U → Side V → model f u v (s*t) ≤ model f U V (-1) := by
  have no := hM437.2 X real
  obtain ⟨W,hw,hx,m⟩ := real
  obtain ⟨Q,hg⟩ := group
  let A := fun i => Q (X i)
  have cfg : Configuration A := ⟨Q.injective.comp hx.1,fun i =>
    (Q.norm_map (X i)).trans (hx.2 _)⟩
  have neg : ¬ hasOpposite A := by
    rintro ⟨i,j,n,e⟩
    apply no
    exact ⟨i,j,n,Q.injective (by rw [map_neg];exact e)⟩
  obtain ⟨u,v,s,t,hu,hv,hs,ht,ne,eq⟩ := split_two cfg neg hg
  let f := fun x => W (2-2*x)
  refine ⟨f,u,v,s,t,Q,⟨W,hw,0,fun x _ => (add_zero _).symm⟩,hu,hv,hs,ht,ne,eq,?_⟩
  intro U V hU hV
  have b := m _ (minus_config hU hV)
  have e : range A ⊆ range (two u v s t) := by rw [eq,two_range u v hs ht]
  rw [chord_eq hx,chord_eq (minus_config hU hV),transport hx Q e,eval _ hu hv hs ht,
    eval _ hU hV (Or.inl rfl) (Or.inr rfl),one_mul] at b
  exact b


private lemma Side.permute {u : Triple} (h : Side u) (p : Equiv.Perm (Fin 3)) :
    Side (u ∘ p) := ⟨fun i => h.pos _,(Equiv.sum_comp p u).trans h.sum⟩

private lemma self_perm (f : ℝ → ℝ) (u : Triple) (p : Equiv.Perm (Fin 3)) :
    selfE f (u ∘ p) = selfE f u :=
  congrArg (fun x => 2*x) (Equiv.sum_comp p fun i => f (2*u i-1))

private lemma symmetric_form (f : ℝ → ℝ) (u v : Triple) :
    model f u v (-1) =
      selfE f u+selfE f v+4*(f (-(∑ i,rr u v i))+
        ∑ i,f ((∑ j,rr u v j)-2*rr u v i)) := by
  simp only [model,crossE,symmE,Fin.sum_univ_three]
  ring_nf

private lemma optimal.permute {f : ℝ → ℝ} {u v : Triple}
    (h : optimal f u v) (p : Equiv.Perm (Fin 3)) :
    optimal f (u ∘ p) (v ∘ p) := by
  intro U V a b
  refine Eq.trans_le ?_ (h U V a b)
  rw [symmetric_form,symmetric_form,self_perm,self_perm]
  change selfE f u+selfE f v+4*(f (-(∑ i,rr u v (p i)))+
    ∑ i,f ((∑ j,rr u v (p j))-2*rr u v (p i))) = _
  rw [Equiv.sum_comp p (rr u v)]
  rw [Equiv.sum_comp p (fun i => f ((∑ j,rr u v j)-2*rr u v i))]

private lemma reverse_order {f g : ℝ → ℝ} {u v : Triple}
    (df : ∀ x < 1,HasDerivAt f (g x) x) (hg : StrictMonoOn g (Iio 1))
    (hu : Side u) (hv : Side v) (opt : optimal f u v) :
    (u 0-u 1)*(v 0-v 1) ≤ 0 := by
  by_contra! bad
  let p : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let V := v ∘ p
  have m := opt u V hu (hv.permute p)
  have e : rr u V 2 = rr u v 2 := by simp [rr,V,p,Equiv.swap_apply_def]
  have sq (a b : Triple) (ha : Side a) (hb : Side b) (i) : rr a b i ^ 2 = a i*b i := by
    rw [rr,mul_pow,Real.sq_sqrt (ha.pos i).le,Real.sq_sqrt (hb.pos i).le]
  have t : rr u V 0*rr u V 1 = rr u v 0*rr u v 1 := by
    simp [rr,V,p]
    ring
  have q : rr u V 0 ^ 2 + rr u V 1 ^ 2 < rr u v 0 ^ 2 + rr u v 1 ^ 2 := by
    rw [sq u V hu (hv.permute p),sq u V hu (hv.permute p),sq u v hu hv,sq u v hu hv]
    simp only [V,Function.comp_apply,p,Equiv.swap_apply_left,Equiv.swap_apply_right]
    linarith
  obtain ⟨a,b,c,d⟩ := arguments hu hv
  have l := symmStrict (x := rr u V 0+rr u V 1) df hg a b (by linarith)
  have r := symmStrict (x := rr u V 0-rr u V 1) df hg c d (by linarith)
  have eq : selfE f V = selfE f v := self_perm f v p
  unfold model crossE at m
  rw [eq,e,neg_one_mul,neg_neg] at m
  linarith


private lemma symmPos {g : ℝ → ℝ} {z x : ℝ}
    (hg : StrictMonoOn g (Iio 1))
    (hp : z+x < 1) (hn : z-x < 1) (px : 0 < x) :
    0 < g (z+x)-g (z-x) :=
  sub_pos.mpr (hg hn hp (show z-x < z+x by linarith))

private noncomputable def vary (u : Triple) (t : ℝ) : Triple := ![u 0+t,u 1-t,u 2]

private lemma vary_zero (u : Triple) : vary u 0 = u := by
  funext i
  fin_cases i <;> simp [vary]

private lemma vary_side {u : Triple} (hu : Side u) : ∀ᶠ t in 𝓝 (0:ℝ), Side (vary u t) := by
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (hu.pos 0)) (hu.pos 1)] with t ht
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · change 0 < u 0+t;linarith [ht.1]
    · exact sub_pos.mpr ht.2
    · exact hu.pos _
  · have h := hu.sum
    rw [Fin.sum_univ_three] at h ⊢
    change (u 0+t)+(u 1-t)+u 2 = 1
    linarith

set_option maxHeartbeats 600000 in
private lemma self_der {f g : ℝ → ℝ} {u : Triple}
    (df : ∀ x < 1, HasDerivAt f (g x) x) (hu : Side u) (e : u 0 = u 1) :
    HasDerivAt (fun t => selfE f (vary u t)) 0 0 := by
  have h : 2*u 0-1 < 1 := by
    have a := hu.sum
    rw [Fin.sum_univ_three] at a
    linarith [hu.pos 1,hu.pos 2]
  let z := 2*u 0-1
  have eq : (fun t => selfE f (vary u t)) = fun t =>
      2*(symmE f z (2*t)+f (2*u 2-1)) := by
    funext t
    rw [selfE,Fin.sum_univ_three]
    change 2*(f (2*(u 0+t)-1)+f (2*(u 1-t)-1)+f (2*u 2-1)) = _
    unfold symmE z
    rw [e]
    ring_nf
  rw [eq]
  have d : HasDerivAt (symmE f z) 0 (2*0) := by
    rw [mul_zero]
    have c := symmD (x := 0) (z := z) df (by rw [add_zero];exact h)
      (by rw [sub_zero];exact h)
    rw [add_zero,sub_zero,sub_self] at c
    exact c
  have a := ((d.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul 2)).add_const
    (f (2*u 2-1))).const_mul 2
  rw [zero_mul,mul_zero] at a
  exact a

private lemma radial_der {u : Triple} (hu : Side u) (v : Triple) :
    HasDerivAt (fun t => rr (vary u t) v 0) (rr u v 0/(2*u 0)) 0 ∧
    HasDerivAt (fun t => rr (vary u t) v 1) (-(rr u v 1/(2*u 1))) 0 := by
  have i := hasDerivAt_id' (0:ℝ)
  have h := hu.pos 0
  have k := hu.pos 1
  constructor
  · convert (((i.const_add (u 0)).sqrt (by simpa using h.ne')).mul_const
      (Real.sqrt (v 0))) using 1
    · rfl
    · simp only [rr,add_zero]
      field_simp
      nlinarith [congrArg (fun x => x*Real.sqrt (v 0)) (Real.sq_sqrt h.le)]
  · convert (((i.const_sub (u 1)).sqrt (by simpa using k.ne')).mul_const
      (Real.sqrt (v 1))) using 1
    · rfl
    · simp only [rr,sub_zero]
      field_simp
      nlinarith [congrArg (fun x => x*Real.sqrt (v 1)) (Real.sq_sqrt k.le)]

set_option maxHeartbeats 700000 in
private lemma tie_le {f g : ℝ → ℝ} {u v : Triple}
    (df : ∀ x < 1,HasDerivAt f (g x) x) (hg : StrictMonoOn g (Iio 1))
    (hu : Side u) (hv : Side v) (opt : optimal f u v) (eq : u 0 = u 1) :
    v 0 ≤ v 1 := by
  by_contra! bad
  let x := rr u v 0
  let y := rr u v 1
  let z := rr u v 2
  have xy : y < x := by
    unfold x y rr
    rw [eq]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hv.pos 1).le bad)
      (Real.sqrt_pos.2 (hu.pos 1))
  have px : 0 < x := rr_pos hu hv _
  have py : 0 < y := rr_pos hu hv _
  obtain ⟨a,b,c,d⟩ := arguments hu hv
  have p := symmD df a b
  have q := symmD df c d
  obtain ⟨dx,dy⟩ := radial_der hu v
  let φ := fun t => rr (vary u t) v 0+rr (vary u t) v 1
  let ψ := fun t => rr (vary u t) v 0-rr (vary u t) v 1
  have p' : HasDerivAt (symmE f (-z)) (g (-z+(x+y))-g (-z-(x+y))) (φ 0) := by
    unfold φ;rw [vary_zero];exact p
  have q' : HasDerivAt (symmE f z) (g (z+(x-y))-g (z-(x-y))) (ψ 0) := by
    unfold ψ;rw [vary_zero];exact q
  have d1 := p'.comp 0 (dx.add dy)
  have d2 := q'.comp 0 (dx.sub dy)
  let L := fun t => model f (vary u t) v (-1)
  have m : IsLocalMin L 0 := by
    filter_upwards [vary_side hu] with t ht
    unfold L
    rw [vary_zero]
    exact opt _ _ ht hv
  have D := ((self_der df hu eq).add_const (selfE f v)).add
    ((d1.add d2).const_mul 4)
  have e : L = (fun t => selfE f (vary u t)+selfE f v)+
      (fun t => 4*((symmE f (-z) ∘ φ + symmE f z ∘ ψ) t)) := by
    funext t
    simp only [L,model,crossE,neg_one_mul,neg_neg,Pi.add_apply,Function.comp_apply]
    rfl
  rw [e] at m
  have zero := m.hasDerivAt_eq_zero D
  have dxy : 0 < rr u v 0/(2*u 0) + -(rr u v 1/(2*u 1)) := by
    rw [eq,← sub_eq_add_neg]
    exact sub_pos.mpr (div_lt_div_of_pos_right xy (mul_pos zero_lt_two (hu.pos 1)))
  have dsum : 0 < rr u v 0/(2*u 0) - -(rr u v 1/(2*u 1)) := by
    rw [sub_neg_eq_add]
    exact add_pos (div_pos px (mul_pos zero_lt_two (hu.pos 0)))
      (div_pos py (mul_pos zero_lt_two (hu.pos 1)))
  have t1 := mul_pos (symmPos hg a b (add_pos px py)) dxy
  have t2 := mul_pos (symmPos hg c d (sub_pos.mpr xy)) dsum
  exact (add_pos_of_nonneg_of_pos le_rfl (mul_pos (by norm_num) (add_pos t1 t2))).ne' zero


private lemma tie {f g : ℝ → ℝ} {u v : Triple}
    (df : ∀ x < 1,HasDerivAt f (g x) x) (hg : StrictMonoOn g (Iio 1))
    (hu : Side u) (hv : Side v) (opt : optimal f u v) (eq : u 0 = u 1) :
    v 0 = v 1 := by
  have a := tie_le df hg hu hv opt eq
  let p : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have e : (u ∘ p) 0 = (u ∘ p) 1 := by simpa [p] using eq.symm
  have b := tie_le df hg (hu.permute p) (hv.permute p) (opt.permute p) e
  exact a.antisymm (by simpa [p] using b)

private lemma ordering {f g : ℝ → ℝ} {u v : Triple}
    (df : ∀ x < 1,HasDerivAt f (g x) x) (hg : StrictMonoOn g (Iio 1))
    (hu : Side u) (hv : Side v) (opt : optimal f u v) :
    ∀ i j,(u i-u j)*(v i-v j) ≤ 0 ∧ (u i=u j ↔ v i=v j) := by
  intro i j
  by_cases eq : i = j
  · simp [eq]
  let q := Equiv.swap (0:Fin 3) i
  let r := q.symm j
  have nz : r ≠ 0 := by
    intro e
    have t := congrArg q e
    exact eq (by simpa [r,q] using t.symm)
  let p := (Equiv.swap 1 r).trans q
  have p0 : p 0 = i := by
    simp [p,Equiv.swap_apply_of_ne_of_ne (show (0:Fin 3) ≠ 1 by decide) nz.symm,q]
  have p1 : p 1 = j := by simp [p,r]
  have neg := reverse_order df hg (hu.permute p) (hv.permute p) (opt.permute p)
  have t1 := tie df hg (hu.permute p) (hv.permute p) (opt.permute p)
  have t2 := tie df hg (hv.permute p) (hu.permute p) (opt.flip.permute p)
  simp only [Function.comp_apply,p0,p1] at neg t1 t2
  exact ⟨neg,t1,t2⟩

end M458Proof

open M458Proof

theorem verifiedM458 (hM437 : M437) (hM201 : M201) (hM202 : M202) : M458 := by
  intro X hX group
  obtain ⟨f,u,v,s,t,Q,hf,hu,hv,hs,ht,ne,rangeEq,m⟩ := decompose hM437 hX group
  obtain ⟨g,df,hg,dg,hg'⟩ := forces hM201 hM202 hf
  have neg := sign_neg df dg hg' hu hv hs ht ne (m _ _ hu hv)
  rw [neg] at m
  have opt : M458Proof.optimal f u v := m
  rcases hs with rfl|rfl
  · have e : t = -1 := by simpa using neg
    subst t
    exact ⟨u,v,⟨fun i => ⟨hu.pos i,hv.pos i⟩,hu.sum,hv.sum,Q,rangeEq⟩,ordering df hg hu hv opt⟩
  · have e : t = 1 := by linarith
    subst t
    rw [Set.union_comm] at rangeEq
    exact ⟨v,u,⟨fun i => ⟨hv.pos i,hu.pos i⟩,hv.sum,hu.sum,Q,rangeEq⟩,ordering df hg hv hu opt.flip⟩

end Sphere.Proofs
