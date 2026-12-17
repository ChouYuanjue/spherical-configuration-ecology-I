import SphereTasks.Part1B
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M139
open Polynomial Filter
noncomputable section

/- A first-order jet is upper triangular with equal diagonal entries. This
   concrete model lets us use ordinary polynomial evaluation throughout. -/
private abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K
variable {K A : Type} [CommRing K] [CommRing A]
private def jet (x u : K) : Mat K := !![x,u;0,x]

private theorem jet_add (x u y v : K) : jet x u + jet y v = jet (x+y) (u+v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jet]

private theorem jet_mul (x u y v : K) : jet x u * jet y v = jet (x*y) (x*v+u*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jet,Matrix.mul_apply,Fin.sum_univ_succ]

private theorem jet_zero : jet (0:K) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jet]

private theorem jet_one : jet (1:K) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jet]

private theorem jet_comm (x u y v : K) : Commute (jet x u) (jet y v) := by
  change _ * _ = _ * _
  rw [jet_mul,jet_mul,mul_comm x y]
  congr 1
  ring

private def Represents (g : A →+* K) (F : A →+* Mat K) : Prop :=
  ∀ a, ∃ u, F a = jet (g a) u

private def liftPoly {g : A →+* K} {F : A →+* Mat K} (h : Represents g F)
    (x v : K) : A[X] →+* Mat K :=
  eval₂RingHom' F (jet x v) fun a => by
    obtain ⟨u,hu⟩ := h a
    rw [hu]
    exact jet_comm _ _ _ _

private theorem lift_C {g : A →+* K} {F : A →+* Mat K} (h : Represents g F)
    (x v : K) (a : A) : liftPoly h x v (C a) = F a :=
  eval₂_C _ _

private theorem lift_X {g : A →+* K} {F : A →+* Mat K} (h : Represents g F)
    (x v : K) : liftPoly h x v X = jet x v :=
  eval₂_X _ _

private theorem chain {g : A →+* K} {F : A →+* Mat K} (h : Represents g F)
    (x : K) (p : A[X]) : ∃ u : K, ∀ v, liftPoly h x v p =
      jet (eval₂RingHom g x p) (u + v * eval₂RingHom g x (derivative p)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    obtain ⟨u,hu⟩ := h a
    exact ⟨u,fun v => by simp [lift_C,hu]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,fun v => ?_⟩
    rw [map_add,ha,hb,jet_add,map_add,map_add,map_add]
    congr 1
    ring
  | monomial n a ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u*x,fun v => ?_⟩
    rw [pow_succ,← mul_assoc,map_mul,hu,lift_X,jet_mul,derivative_mul (g:=X),derivative_X]
    simp only [map_add,map_mul,map_one,show eval₂RingHom g x X = x from eval₂_X _ _]
    congr 1
    ring

private theorem represents_poly {g : A →+* K} {F : A →+* Mat K}
    (h : Represents g F) (x v : K) :
    Represents (eval₂RingHom g x) (liftPoly h x v) := by
  intro p
  obtain ⟨u,hu⟩ := chain h x p
  exact ⟨_,hu v⟩

/-- A lifted homomorphism killing all the relations descends to the image. -/
private theorem descend {g : A →+* K} {F : A →+* Mat K} (h : Represents g F)
    (hk : ∀ a, g a = 0 → F a = 0) :
    ∃ L : g.range →+* Mat K, Represents g.range.subtype L ∧
      ∀ a, L (g.rangeRestrict a) = F a := by
  obtain ⟨s,hs⟩ := g.rangeRestrict_surjective.hasRightInverse
  have hr : RingHom.ker g.rangeRestrict ≤ RingHom.ker F := by
    intro a ha
    exact RingHom.mem_ker.mpr (hk a (congrArg Subtype.val (RingHom.mem_ker.mp ha)))
  let L := RingHom.liftOfRightInverse g.rangeRestrict s hs ⟨F,hr⟩
  have he (a : A) : L (g.rangeRestrict a) = F a :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨L,?_,he⟩
  intro a
  obtain ⟨b,rfl⟩ := g.rangeRestrict_surjective a
  rw [he]
  exact h b

variable [IsDomain K] [IsDomain A]

/-- Pseudo-division by a least-degree relation. Multiplying by its leading
    coefficient suffices, so the coefficient ring need not be a field. -/
private theorem kill_relations {g : A →+* K} {F : A →+* Mat K}
    (h : Represents g F) (hg : Function.Injective g) (x v : K)
    {p : A[X]} (hp : p ≠ 0) (hp0 : eval₂RingHom g x p = 0)
    (hmin : ∀ q : A[X], q ≠ 0 → eval₂RingHom g x q = 0 → p.natDegree ≤ q.natDegree)
    (hkill : liftPoly h x v p = 0) :
    ∀ q, eval₂RingHom g x q = 0 → liftPoly h x v q = 0 := by
  have aux (m : ℕ) : ∀ q : A[X], q.natDegree = m → eval₂RingHom g x q = 0 →
      liftPoly h x v q = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro q hqm hq
      by_cases hq0 : q = 0
      · rw [hq0,map_zero]
      have hle := hmin q hq0 hq
      let k := q.natDegree - p.natDegree
      have hkp : k + p.natDegree = q.natDegree := Nat.sub_add_cancel hle
      have ha := leadingCoeff_ne_zero.mpr hp
      have hb := leadingCoeff_ne_zero.mpr hq0
      let r := C p.leadingCoeff * q - C q.leadingCoeff * X^k * p
      have hr : r.degree < q.degree := by
        have hn : C p.leadingCoeff * q ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) hq0
        have hd : C q.leadingCoeff * X^k * p ≠ 0 :=
          mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero k X_ne_zero)) hp
        have he : (C p.leadingCoeff * q).degree = (C q.leadingCoeff * X^k * p).degree := by
          rw [degree_eq_natDegree hn,degree_eq_natDegree hd,natDegree_C_mul ha,
            natDegree_mul (mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero k X_ne_zero)) hp,
            natDegree_C_mul hb,natDegree_X_pow,hkp]
        have hf : (C p.leadingCoeff * q).leadingCoeff =
            (C q.leadingCoeff * X^k * p).leadingCoeff := by
          rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,
            leadingCoeff_C,leadingCoeff_X_pow,mul_one,mul_comm]
        simpa only [degree_C_mul ha] using degree_sub_lt_left he hn hf
      have hr0 : eval₂RingHom g x r = 0 := by
        unfold r
        rw [map_sub,map_mul,hq,mul_zero,map_mul,hp0,mul_zero,sub_zero]
      have hR : liftPoly h x v r = 0 := by
        by_cases hz : r = 0
        · rw [hz,map_zero]
        exact ih r.natDegree ((natDegree_lt_natDegree hz hr).trans_eq hqm) r rfl hr0
      obtain ⟨u,hu⟩ := h p.leadingCoeff
      obtain ⟨t,ht⟩ := represents_poly h x v q
      rw [hq] at ht
      unfold r at hR
      rw [map_sub,map_mul,lift_C,map_mul,hkill,mul_zero,sub_zero,hu,ht,jet_mul] at hR
      have hz := congrArg (fun M : Mat K => M 0 1) hR
      have he : g p.leadingCoeff * t = 0 := by simpa [jet] using hz
      have hn : g p.leadingCoeff ≠ 0 := fun e => ha (hg (e.trans (map_zero g).symm))
      rw [ht,(mul_eq_zero.mp he).resolve_left hn,jet_zero]
  exact fun q => aux _ q rfl

private theorem extend [CharZero A] (hu : ∀ x : K, x ≠ 0 → ∃ y, y*x = 1)
    {g : A →+* K} {F : A →+* Mat K} (h : Represents g F) (hg : Function.Injective g)
    (x : K) : ∃ v, ∀ q, eval₂RingHom g x q = 0 → liftPoly h x v q = 0 := by
  classical
  let R := fun n : ℕ => ∃ q : A[X], q ≠ 0 ∧ eval₂RingHom g x q = 0 ∧ q.natDegree = n
  by_cases hr : ∃ n,R n
  · obtain ⟨p,hp,hp0,hpn⟩ := Nat.find_spec hr
    have hmin (q : A[X]) (hq : q ≠ 0) (he : eval₂RingHom g x q = 0) :
        p.natDegree ≤ q.natDegree := hpn.le.trans (Nat.find_min' hr ⟨q,hq,he,rfl⟩)
    have hn : p.natDegree ≠ 0 := by
      intro hn
      have he := eq_C_of_natDegree_eq_zero hn
      rw [he,show eval₂RingHom g x (C (p.coeff 0)) = g (p.coeff 0) from eval₂_C _ _] at hp0
      exact hp (he.trans (by rw [hg (hp0.trans (map_zero g).symm),map_zero]))
    have hd : eval₂RingHom g x (derivative p) ≠ 0 := fun e =>
      (natDegree_derivative_lt hn).not_ge (hmin _ (derivative_ne_zero.mpr hn) e)
    obtain ⟨d,hd'⟩ := hu _ hd
    obtain ⟨u,he⟩ := chain h x p
    refine ⟨-u*d,kill_relations h hg x _ hp hp0 hmin ?_⟩
    rw [he,hp0,mul_assoc,hd',mul_one,add_neg_cancel,jet_zero]
  · refine ⟨0,fun q hq => ?_⟩
    by_cases hq0 : q = 0
    · rw [hq0,map_zero]
    exact (hr ⟨_,q,hq0,hq,rfl⟩).elim

private def constants (g : A →+* K) : A →+* Mat K where
  toFun x := jet (g x) 0
  map_zero' := by rw [map_zero,jet_zero]
  map_one' := by rw [map_one,jet_one]
  map_add' x y := by rw [map_add,jet_add,add_zero]
  map_mul' x y := by rw [map_mul,jet_mul,mul_zero,zero_mul,add_zero]

/-- Adjoin only the finitely many coordinates that occur in the problem. -/
private theorem finite_extension [CharZero K]
    (hu : ∀ x : K, x ≠ 0 → ∃ y, y*x = 1)
    (g : ℝ →+* K) (t : K) (ht : ∀ p : ℝ[X], eval₂RingHom g t p = 0 → p = 0)
    (s : Finset K) :
    ∃ (S : Subring K) (L : S →+* Mat K), Represents S.subtype L ∧
      (∃ a : S, (a : K) = t ∧ L a = jet t 1) ∧ ∀ x ∈ s, x ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hc : Represents g (constants g) := fun _ => ⟨0,rfl⟩
    obtain ⟨L,hL,he⟩ := descend (represents_poly hc t 1)
      (fun p hp => by rw [ht p hp,map_zero])
    refine ⟨_,L,hL,⟨(eval₂RingHom g t).rangeRestrict X,eval₂_X g t,?_⟩,by simp⟩
    rw [he,lift_X]
  | @insert x s _ ih =>
    obtain ⟨S,L,hL,⟨a,ha,ha'⟩,hs⟩ := ih
    obtain ⟨v,hv⟩ := extend hu hL (fun _ _ h => Subtype.ext h) x
    obtain ⟨N,hN,he⟩ := descend (represents_poly hL x v) hv
    let e := eval₂RingHom S.subtype x
    have ev (b : S) : e (C b) = b.val := eval₂_C _ _
    refine ⟨_,N,hN,⟨e.rangeRestrict (C a),(ev a).trans ha,?_⟩,?_⟩
    · unfold e; rw [he,lift_C,ha']
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact ⟨X,eval₂_X _ _⟩
      · exact ⟨C ⟨y,hs y h⟩,ev _⟩

/- The distinct exceptional values, if infinite, give a transcendental
   parameter in an ultrapower of the reals. -/
private abbrev U := Ultrafilter.of (Filter.cofinite : Filter ℕ)
private abbrev G := Germ (U : Filter ℕ) ℝ
private abbrev germ : (ℕ → ℝ) →+* G := Germ.coeRingHom _
private def base : ℝ →+* G where
  toFun t := germ (fun _ => t)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem germ_eq {f g : ℕ → ℝ} : germ f = germ g ↔ ∀ᶠ i in (U : Filter ℕ), f i = g i :=
  Germ.coe_eq

private theorem inverse (x : G) : x ≠ 0 → ∃ y, y*x = 1 := by
  induction x using Germ.inductionOn with
  | _ f =>
    intro h
    have he : ∀ᶠ i in (U : Filter ℕ), f i = 0 ∨ f i ≠ 0 :=
      Eventually.of_forall fun _ => em _
    rcases Ultrafilter.eventually_or.mp he with hz|hn
    · exact (h (germ_eq (f:=f) (g:=fun _ => 0) |>.mpr hz)).elim
    · refine ⟨germ (fun i => (f i)⁻¹),?_⟩
      exact (germ_eq (f:=fun i => (f i)⁻¹ * f i) (g:=fun _ => 1)).mpr
        (hn.mono fun i hi => inv_mul_cancel₀ hi)

private theorem domain : IsDomain G := by
  let _ : NoZeroDivisors G := by
    constructor
    intro a b h
    by_cases ha : a = 0
    · exact Or.inl ha
    obtain ⟨u,hu⟩ := inverse a ha
    right
    rw [← one_mul b,← hu,mul_assoc,h,mul_zero]
  exact NoZeroDivisors.to_isDomain _

private theorem charZero : CharZero G := by
  constructor
  intro m n h
  have he : germ (fun _ => (m:ℝ)) = germ (fun _ => (n:ℝ)) := by
    change base (m:ℝ) = base (n:ℝ)
    simpa only [map_natCast] using h
  obtain ⟨_,ha⟩ := (germ_eq.mp he).exists
  exact Nat.cast_injective (R:=ℝ) ha

private theorem value (q : ℕ → ℝ) (p : ℝ[X]) :
    eval₂RingHom base (germ q) p = germ (fun i => p.eval (q i)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact eval₂_C _ _
  | add p r hp hr =>
    rw [map_add,hp,hr]
    simp only [eval_add]
    rfl
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,ih,show eval₂RingHom base (germ q) X = germ q from eval₂_X _ _]
    simp only [eval_mul,eval_X]
    rfl

private theorem transcendence (q : ℕ → ℝ) (hq : Function.Injective q)
    (p : ℝ[X]) (hp : eval₂RingHom base (germ q) p = 0) : p = 0 := by
  by_contra hne
  have hf := (Polynomial.finite_setOfPred_isRoot hne).preimage hq.injOn
  have h : ∀ᶠ i in (U : Filter ℕ), ¬ p.IsRoot (q i) :=
    hf.eventually_cofinite_notMem.filter_mono (Ultrafilter.of_le cofinite)
  rw [value] at hp
  have he := (germ_eq (g:=fun _ => 0)).mp hp
  obtain ⟨i,hn,hz⟩ := (h.and he).exists
  exact hn hz

private theorem germ_rep (x : G) : ∃ f, germ f = x := by
  induction x using Germ.inductionOn with
  | _ f => exact ⟨f,rfl⟩

/- Rel x u says that the two sequences represent a function and its
   formal velocity. Evaluation respects all polynomial identities. -/
private def Rel {S : Subring G} (L : S →+* Mat G) (x u : ℕ → ℝ) : Prop :=
  ∃ a : S, a.val = germ x ∧ L a = jet (germ x) (germ u)

variable {S : Subring G} {L : S →+* Mat G}
variable {x y u v : ℕ → ℝ}

private theorem Rel.add (h : Rel L x u) (k : Rel L y v) :
    Rel L (fun i => x i + y i) (fun i => u i + v i) := by
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨b,hb,hb'⟩ := k
  refine ⟨a+b,?_,?_⟩
  · change a.val + b.val = germ x + germ y
    rw [ha,hb]
  · rw [map_add,ha',hb',jet_add]
    rfl

private theorem Rel.mul (h : Rel L x u) (k : Rel L y v) :
    Rel L (fun i => x i * y i) (fun i => x i * v i + u i * y i) := by
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨b,hb,hb'⟩ := k
  refine ⟨a*b,?_,?_⟩
  · change a.val * b.val = germ x * germ y
    rw [ha,hb]
  · rw [map_mul,ha',hb',jet_mul]
    rfl

private theorem rel_zero : Rel L (fun _ => 0) (fun _ => 0) :=
  ⟨0,rfl,by rw [map_zero]; exact jet_zero.symm⟩

private theorem rel_one : Rel L (fun _ => 1) (fun _ => 0) :=
  ⟨1,rfl,by rw [map_one]; exact jet_one.symm⟩

private theorem rel_sum {ι : Type} (s : Finset ι) (x u : ι → ℕ → ℝ)
    (h : ∀ j, Rel L (x j) (u j)) :
    Rel L (fun i => ∑ j ∈ s,x j i) (fun i => ∑ j ∈ s,u j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (rel_zero (L:=L))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

private theorem Rel.equal (h : Rel L x u) (k : Rel L y v)
    (he : ∀ᶠ i in (U : Filter ℕ), x i = y i) :
    ∀ᶠ i in (U : Filter ℕ), u i = v i := by
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨b,hb,hb'⟩ := k
  have hab : a = b := Subtype.ext (ha.trans ((germ_eq.mpr he).trans hb.symm))
  have hL := congrArg L hab
  rw [ha',hb'] at hL
  exact germ_eq.mp (congrArg (fun M : Mat G => M 0 1) hL)

private theorem rel_inner {x y u v : ℕ → E}
    (hx : ∀ r, Rel L (fun i => x i r) (fun i => u i r))
    (hy : ∀ r, Rel L (fun i => y i r) (fun i => v i r)) :
    Rel L (fun i => ⟪x i,y i⟫) (fun i => ⟪u i,y i⟫ + ⟪x i,v i⟫) := by
  have h := rel_sum Finset.univ _ _ (fun r => (hy r).mul (hx r))
  simpa [PiLp.inner_apply,Finset.sum_add_distrib] using h

variable {n : ℕ}

private theorem velocities (q : ℕ → ℝ) (hq : Function.Injective q) (X : ℕ → Points n) :
    ∃ (S : Subring G) (L : S →+* Mat G) (V : ℕ → Points n),
      Rel L q (fun _ => 1) ∧ ∀ i r, Rel L (fun k => X k i r) (fun k => V k i r) := by
  classical
  let _ : IsDomain G := domain
  let _ : CharZero G := charZero
  let x := fun p : Fin n × Fin 3 => germ (fun k => X k p.1 p.2)
  obtain ⟨S,L,hL,ht,hs⟩ := finite_extension inverse base _ (transcendence q hq)
    (Finset.univ.image x)
  have hv (i : Fin n) (r : Fin 3) :
      ∃ f : ℕ → ℝ, Rel L (fun k => X k i r) f := by
    let a : S := ⟨x (i,r),hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    obtain ⟨u,hu⟩ := hL a
    obtain ⟨f,rfl⟩ := germ_rep u
    exact ⟨f,a,rfl,hu⟩
  choose f hf using hv
  exact ⟨S,L,fun k i => WithLp.toLp 2 (fun r => f i r k),ht,hf⟩

private theorem contradiction (q : ℕ → ℝ) (hq : Function.Injective q)
    (X : ℕ → Points n) (w : ℕ → GramMat n) (hx : ∀ k, Configuration (X k))
    (hc : ∀ k, Centered (X k)) (hw : ∀ k, contactWeights (X k) (q k) 0 (w k)) : False := by
  obtain ⟨S,L,V,hq',hv⟩ := velocities q hq X
  have he (i j : Fin n) :
      Rel L (fun k => ⟪X k i,X k j⟫) (fun k => edgeD (X k) (V k) i j) :=
    rel_inner (x:=fun k => X k i) (u:=fun k => V k i)
      (y:=fun k => X k j) (v:=fun k => V k j) (hv i) (hv j)
  have ht : ∀ᶠ k in (U : Filter ℕ), Tangent (X k) (V k) := by
    unfold Tangent
    refine eventually_all.mpr fun i => ?_
    have h := (he i i).equal rel_one (Eventually.of_forall
      (fun k => by simp [(hx k).2]))
    refine h.mono fun k hk => ?_
    change ⟪V k i,X k i⟫ + ⟪X k i,V k i⟫ = 0 at hk
    rw [real_inner_comm (X k i)] at hk
    linarith
  have hs : ∀ᶠ k in (U : Filter ℕ), Centered (V k) := by
    have hsum (r : Fin 3) :
        ∀ᶠ k in (U : Filter ℕ), ∑ i, V k i r = 0 := by
      have h := rel_sum Finset.univ _ _ (fun i => hv i r)
      refine h.equal rel_zero (Eventually.of_forall fun k => ?_)
      have he' := congrArg (fun z : E => z r) (hc k)
      simpa using he'
    refine (eventually_all.mpr hsum).mono fun k hk => ?_
    unfold Centered
    apply PiLp.ext
    intro r
    simpa using hk r
  have ha : ∀ᶠ k in (U : Filter ℕ), ∀ i j,
      w k i j * edgeD (X k) (V k) i j = w k i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h : ∀ᶠ k in (U : Filter ℕ), w k i j = 0 ∨ ⟪X k i,X k j⟫ = q k := by
      refine Eventually.of_forall fun k => ?_
      obtain ⟨h0,hp⟩ := (hw k).2.1 i j
      exact h0.eq_or_lt.imp Eq.symm fun hp' => (hp hp').2
    rcases Ultrafilter.eventually_or.mp h with hz|hq''
    · exact hz.mono fun k hk => by rw [hk,zero_mul]
    · exact ((he i j).equal hq' hq'').mono fun k hk => by rw [hk,mul_one]
  obtain ⟨k,hvk,hsk,hak⟩ := (ht.and (hs.and ha)).exists
  have h0 := (hw k).2.2.2 (V k) hvk hsk
  have h1 := (hw k).2.2.1
  simp only [zero_mul,zero_add,hak] at h0
  rw [zero_add,h0] at h1
  exact zero_ne_one h1

end

end M139

theorem verifiedM139 (hM136 : M136) : M139 := by
  intro n
  let T := {q : ℝ | ∃ (X : Points n) (w : GramMat n), Configuration X ∧
    FullRank X ∧ Centered X ∧ MaxLe X q ∧ contactWeights X q 0 w}
  change T.Finite
  by_contra h
  let e := Set.Infinite.natEmbedding T h
  let q := fun i => (e i).val
  have hq : Function.Injective q := Subtype.val_injective.comp e.injective
  have ht (i : ℕ) : ∃ (X : Points n) (w : GramMat n), Configuration X ∧
      FullRank X ∧ Centered X ∧ MaxLe X (q i) ∧ contactWeights X (q i) 0 w := (e i).property
  choose X w hx _ hc _ hw using ht
  exact M139.contradiction q hq X w hx hc hw

end Sphere.Proofs
