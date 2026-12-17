import SphereTasks.Part1A
import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
open Filter Topology

namespace M501Proof

variable {n : ℕ} {X : Points n}

noncomputable def skew : Submodule ℝ (E →L[ℝ] E) where
  carrier := {A | ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro A B hA hB x y
    simp only [add_apply,inner_add_left,inner_add_right]
    linarith [hA x y,hB x y]
  smul_mem' := by
    intro k A hA x y
    simp only [smul_apply,real_inner_smul_left,real_inner_smul_right]
    rw [← mul_add,hA,mul_zero]


open NormedSpace

private lemma exp_inner (A : skew) (x y : E) :
    ⟪exp A.val x,exp A.val y⟫ = ⟪x,y⟫ := by
  let R := fun t : ℝ => exp (t • A.val)
  have dv (w : E) (t : ℝ) :
      HasDerivAt (fun s => R s w) (A.val (R t w)) t := by
    have d := (hasDerivAt_exp_smul_const' A.val t).clm_apply (hasDerivAt_const t w)
    rw [map_zero,add_zero] at d
    exact d
  let f := fun t => ⟪R t x,R t y⟫
  have df (t) : HasDerivAt f 0 t := by
    have H := (dv x t).inner ℝ (dv y t)
    convert H using 1
    linarith [A.property (R t x) (R t y)]
  have e := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
    (fun t => (df t).deriv) 1 0
  unfold f R at e
  rw [zero_smul ℝ A.val,one_smul ℝ A.val,exp_zero] at e
  exact e

private lemma line {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (a b : P) : HasDerivAt (fun s : ℝ => a+s • b) b 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a

private lemma along {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {F : P → Q} {a : P}
    (h : DifferentiableAt ℝ F a) (p : P) :
    HasDerivAt (fun t : ℝ => F (a+t • p)) (fderiv ℝ F a p) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line a p) (by simp)


/-- The spherical exponential can be expressed without dividing by the
    speed: use the rank-two skew generator formed by the point and velocity. -/
private noncomputable def gen (x : E) : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap <|
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun w => ⟪x,w⟫ • v - ⟪v,w⟫ • x
          map_add' := by
            intro y z
            rw [inner_add_right,inner_add_right,add_smul,add_smul];abel
          map_smul' := by
            intro c y
            rw [real_inner_smul_right,real_inner_smul_right,RingHom.id_apply,
              mul_smul,mul_smul,smul_sub] }
      map_add' := by
        intro v w
        ext y : 1
        change ⟪x,y⟫ • (v+w) - ⟪v+w,y⟫ • x =
          (⟪x,y⟫ • v - ⟪v,y⟫ • x) + (⟪x,y⟫ • w - ⟪w,y⟫ • x)
        rw [inner_add_left,smul_add,add_smul];abel
      map_smul' := by
        intro c v
        ext y : 1
        change ⟪x,y⟫ • c • v - ⟪c • v,y⟫ • x = c • (⟪x,y⟫ • v - ⟪v,y⟫ • x)
        rw [real_inner_smul_left,smul_sub,mul_smul,smul_comm ⟪x,y⟫ c] }

private lemma gen_apply (x v w : E) : gen x v w = ⟪x,w⟫ • v - ⟪v,w⟫ • x := rfl

private lemma orbit_eq {x v : E} (unit : ‖x‖ = 1) (orth : ⟪x,v⟫ = 0) :
    exp (gen x v) x = Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v := by
  by_cases h : v = 0
  · simp [h]
  let A := gen x v
  have nz := norm_ne_zero_iff.mpr h
  have xx : A x = v := by
    rw [show A = gen x v from rfl,gen_apply,real_inner_self_eq_norm_sq,unit,real_inner_comm,
      orth,one_pow,one_smul,zero_smul,sub_zero]
  have vv : A v = -(‖v‖^2) • x := by
    rw [show A = gen x v from rfl,gen_apply,real_inner_self_eq_norm_sq,orth,zero_smul,zero_sub,
      neg_smul]
  let P := fun t : ℝ => Real.cos (t*‖v‖) • x + (Real.sin (t*‖v‖)/‖v‖) • v
  let R := fun t : ℝ => exp (t • A) x
  have dp (t : ℝ) : HasDerivAt P (A (P t)) t := by
    have d := (hasDerivAt_id' t).mul_const ‖v‖
    have g := (d.cos.smul_const x).add ((d.sin.div_const ‖v‖).smul_const v)
    unfold P
    rw [map_add,map_smul,map_smul,xx,vv,smul_smul,add_comm]
    convert g using 1
    rw [one_mul,mul_div_cancel_right₀ _ nz]
    congr 2
    field_simp
  have dr (t : ℝ) : HasDerivAt R (A (R t)) t := by
    have d := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
    rw [map_zero,add_zero] at d
    exact d
  let f := fun t => ⟪R t-P t,R t-P t⟫
  have df (t) : HasDerivAt f 0 t := by
    have d := (dr t).sub (dp t)
    rw [← map_sub] at d
    convert d.inner ℝ d using 1
    suffices ∀ z : E, 0 = ⟪z,A z⟫ + ⟪A z,z⟫ from this _
    intro z
    unfold A
    rw [gen_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm v z,real_inner_comm x z]
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
    (fun t => (df t).deriv) 1 0
  have r : R 0 = x := by unfold R;rw [zero_smul ℝ A,exp_zero];rfl
  have p : P 0 = x := by simp [P]
  unfold f at e
  rw [p,r,sub_self,inner_zero_left] at e
  have sol := sub_eq_zero.mp (inner_self_eq_zero.mp e)
  simpa only [R,P,A,one_smul,one_mul] using sol


private lemma determined (rk : FullRank X) {A B : E →L[ℝ] E}
    (h : ∀ i, A (X i) = B (X i)) : A = B := by
  ext x : 1
  have hx : x ∈ Submodule.span ℝ (Set.range X) := by rw [rk];exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | zero => rw [map_zero,map_zero]
  | add x y _ _ a b => rw [map_add,map_add,a,b]
  | smul c x _ a => rw [map_smul,map_smul,a]


set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 520000 in
private lemma project (X v : Points n) :
    ∃ A : skew, ∀ B : skew, (∑ i, ⟪v i - A.val (X i),B.val (X i)⟫) = 0 := by
  let T : skew →ₗ[ℝ] PiLp 2 (fun _ : Fin n => E) :=
    { toFun := fun A => WithLp.toLp 2 fun i => A.val (X i)
      map_add' := by intro A B;rfl
      map_smul' := by intro c A;rfl }
  obtain ⟨_,⟨A,rfl⟩,z,hz,e⟩ :=
    T.range.exists_add_mem_mem_orthogonal (WithLp.toLp 2 v)
  have ez : WithLp.toLp 2 v - T A = z := sub_eq_of_eq_add' e
  refine ⟨A,fun B => ?_⟩
  have h : ⟪T B,z⟫ = 0 := hz _ ⟨B,rfl⟩
  rw [real_inner_comm,← ez,PiLp.inner_apply] at h
  exact h

private lemma split (c : Configuration X)
    (v : Points n) : ∃ w : Points n, ∃ t : Vec n, ∃ A : skew,
      normalSlice X w ∧ ∀ i, v i = (w i + t i • X i) + A.val (X i) := by
  let t : Vec n := fun i => ⟪X i,v i⟫
  let u := fun i => v i - t i • X i
  obtain ⟨A,hA⟩ := project X u
  let w := fun i => u i - A.val (X i)
  refine ⟨w,t,A,⟨?_,?_⟩,?_⟩
  · intro i
    have h := A.property (X i) (X i)
    rw [real_inner_comm (X i)] at h
    unfold w u t
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,c.2]
    linarith
  · rintro z ⟨B,b,e⟩
    simp only [e]
    exact hA ⟨B.toContinuousLinearMap,b⟩
  · intro i
    unfold w u
    abel


set_option maxHeartbeats 640000 in
/-- A local openness criterion allowing the ambient infinitesimal rotations.
    Only the Gram matrix of the preimage will be needed. -/
private lemma cover {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {φ : P → Points n} {a : P} {D : P →L[ℝ] Points n}
    (h : HasStrictFDerivAt φ D a)
    (decomp : ∀ v : Points n, ∃ p : P, ∃ A : skew, ∀ i, v i = D p i + A.val (φ a i))
    {U : Set P} (hU : U ∈ 𝓝 a) :
    ∀ᶠ Z in 𝓝 (φ a), ∃ p ∈ U, ∀ i j, ⟪Z i,Z j⟫ = ⟪φ p i,φ p j⟫ := by
  let F := fun z : P × skew => fun i => exp z.2.val (φ z.1 i)
  let l := ContinuousLinearMap.fst ℝ P skew
  let r := skew.subtypeL.comp (ContinuousLinearMap.snd ℝ P skew)
  let c := (a,(0 : skew))
  have lr : HasStrictFDerivAt r r c := by apply ContinuousLinearMap.hasStrictFDerivAt
  have er : HasStrictFDerivAt exp (1 : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) (r c) :=
    hasStrictFDerivAt_exp_zero
  have dR := er.comp c lr
  have ll : HasStrictFDerivAt l l c := by apply ContinuousLinearMap.hasStrictFDerivAt
  have h₀ : HasStrictFDerivAt φ D (l c) := h
  have dφ := h₀.comp (f := l) (f' := l) c ll
  let K (i : Fin n) : Points n →L[ℝ] E := ContinuousLinearMap.proj i
  have dk (i) : HasStrictFDerivAt (K i) (K i) (φ (l c)) := by apply ContinuousLinearMap.hasStrictFDerivAt
  have d (i) := dR.clm_apply ((dk i).comp c dφ)
  have dF := hasStrictFDerivAt_pi.mpr d
  have eq : F c = φ a := by
    funext i
    simp [F,c]
  have hd : HasStrictFDerivAt F _ c := dF
  rw [← eq,← hd.map_nhds_eq_of_surj]
  · have hu : ∀ᶠ z : P × skew in 𝓝 c, z.1 ∈ U :=
      (continuousAt_fst (p := c)).eventually hU
    change ∀ᶠ z in 𝓝 c, ∃ p ∈ U, ∀ i j, ⟪F z i,F z j⟫ = ⟪φ p i,φ p j⟫
    apply hu.mono
    intro z hz
    exact ⟨z.1,hz,fun i j => exp_inner z.2 (φ z.1 i) (φ z.1 j)⟩
  · apply LinearMap.range_eq_top.mpr
    intro v
    obtain ⟨p,A,e⟩ := decomp v
    refine ⟨(p,A),?_⟩
    funext i
    simp [l,r,c,K,e i]


private lemma unit_slice (c : Configuration X) {v : Points n} (t : Tangent X v) :
    UnitPoints (onSlice X v) := by
  intro i
  have skewed : gen (X i) (v i) ∈ skew := by
    intro x y
    rw [gen_apply,gen_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (X i) x,real_inner_comm (v i) x]
    ring
  have e : ⟪onSlice X v i,onSlice X v i⟫ = ⟪X i,X i⟫ := by
    have a : onSlice X v i = exp (gen (X i) (v i)) (X i) := by
      simpa only [onSlice,sphericalPath,one_mul] using (orbit_eq (c.2 i) (t i)).symm
    rw [a]
    exact exp_inner ⟨_,skewed⟩ _ _
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,c.2] at e
  nlinarith [norm_nonneg (onSlice X v i)]

variable {k : ℕ} {L : Vec k →ₗ[ℝ] Points n}

private lemma slice_cont (c : Configuration X)
    (range : Set.range L = {v | normalSlice X v}) :
    Continuous (fun p => onSlice X (L p)) := by
  apply continuous_pi
  intro i
  have e : (fun p => onSlice X (L p) i) = fun p => exp (gen (X i) (L p i)) (X i) := by
    funext p
    have n : normalSlice X (L p) := by
      change L p ∈ {v | normalSlice X v};rw [← range];exact ⟨p,rfl⟩
    simpa only [onSlice,sphericalPath,one_mul] using (orbit_eq (c.2 i) (n.1 i)).symm
  rw [e]
  have co : Continuous (fun p => gen (X i) (L p i)) :=
    (gen _).continuous.comp (continuous_apply i |>.comp L.continuous_of_finiteDimensional)
  exact ((show Continuous (exp : (E →L[ℝ] E) → (E →L[ℝ] E)) from
    continuous_iff_continuousAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt).comp co).clm_apply
      continuous_const

set_option maxHeartbeats 720000 in
private lemma reach (c : Configuration X) (gram : M101)
    (range : Set.range L = {v | normalSlice X v}) (r : ℝ) (pos : 0 < r) :
    ∀ᶠ Z in 𝓝 X, Configuration Z →
      ∃ v, normalSlice X v ∧ ‖v‖ < r ∧ shape Z = shape (onSlice X v) := by
  let P := Vec k × Vec n
  let φ : P → Points n := fun p i => (1+p.2 i) • onSlice X (L p.1) i
  let l : P →L[ℝ] Points n := L.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)
  let a (i : Fin n) : P →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let b (i : Fin n) : P →L[ℝ] (E →L[ℝ] E) :=
    (gen (X i)).comp ((ContinuousLinearMap.proj i).comp l)
  have hn (p) : normalSlice X (L p) := by
    change L p ∈ {v | normalSlice X v}
    rw [← range];exact ⟨p,rfl⟩
  have form (i : Fin _) : (fun p => φ p i) = fun p => (1+a i p) • exp (b i p) (X i) := by
    funext p
    change (1+a i p) • onSlice X (L p.1) i = (1+a i p) • exp (gen (X i) (L p.1 i)) (X i)
    rw [orbit_eq (c.2 i) ((hn p.1).1 i)]
    simp only [onSlice,sphericalPath,one_mul]
  have eq : φ 0 = X := by funext i;simp [φ,onSlice,sphericalPath]
  have reg : ContDiffAt ℝ 1 φ 0 := by
    apply contDiffAt_pi.mpr
    intro i
    rw [form]
    exact (contDiffAt_const.add (a i).contDiff.contDiffAt).smul
      (((exp_analytic (𝕂 := ℝ) _).contDiffAt.comp 0
        (b i).contDiff.contDiffAt).clm_apply contDiffAt_const)
  have dif := reg.differentiableAt one_ne_zero
  let D := fderiv ℝ φ 0
  have action (p : P) (i) : D p i = L p.1 i + p.2 i • X i := by
    have d := hasDerivAt_pi.mp (along dif p) i
    have b0 : b i p (X i) = L p.1 i := by
      change gen (X i) (L p.1 i) _ = _
      rw [gen_apply,real_inner_self_eq_norm_sq,c.2,real_inner_comm, (hn p.1).1,
        one_pow,one_smul,zero_smul,sub_zero]
    have e : HasDerivAt (fun t : ℝ => exp (t • b i p) (X i)) (L p.1 i) 0 := by
      have d' := (hasDerivAt_exp_smul_const (b i p) (0:ℝ)).clm_apply (hasDerivAt_const 0 (X i))
      rw [zero_smul ℝ (b i p),exp_zero,one_mul,b0,map_zero,add_zero] at d'
      exact d'
    have z := (((hasDerivAt_id' (0:ℝ)).mul_const (a i p)).const_add 1).smul e
    rw [zero_smul ℝ (b i p),exp_zero,one_mul,zero_mul,add_zero,one_smul] at z
    apply d.unique
    simp only [zero_add,show ∀ x, φ x i = _ from congrFun (form i),map_smul,smul_eq_mul]
    exact z
  have onto (v : Points _) : ∃ p, ∃ A : skew, ∀ i, v i = D p i + A.val (φ 0 i) := by
    obtain ⟨w,t,A,hw,e⟩ := split c v
    obtain ⟨p,rfl⟩ := (show w ∈ Set.range L by rw [range];exact hw)
    exact ⟨(p,t),A,fun i => by rw [action,eq];exact e i⟩
  let V : Set P := {p | ‖L p.1‖ < r ∧ ∀ i, 0 < 1+p.2 i}
  have mem : V ∈ 𝓝 (0:P) := by
    have small : ∀ᶠ p : P in 𝓝 0, ‖l p‖ < r :=
      (l.continuous.norm.continuousAt.eventually (gt_mem_nhds (by simpa using pos)))
    have plus : ∀ᶠ p : P in 𝓝 0, ∀ i, 0 < 1+a i p := by
      rw [Filter.eventually_all]
      exact fun i => (continuousAt_const.add (a i).continuous.continuousAt).eventually
        (lt_mem_nhds (by simp))
    exact small.and plus
  have ev := cover (reg.hasStrictFDerivAt dif.hasFDerivAt one_ne_zero) onto mem
  rw [eq] at ev
  filter_upwards [ev] with Z hz
  intro conf
  obtain ⟨p,⟨small,hp⟩,h⟩ := hz
  have u := unit_slice c (hn p.1).1
  have e (i) : φ p i = onSlice X (L p.1) i := by
    have he := h i i
    rw [real_inner_self_eq_norm_sq,conf.2,real_inner_self_eq_norm_sq] at he
    unfold φ at he ⊢
    rw [norm_smul,u,Real.norm_eq_abs,abs_of_pos (hp i)] at he
    rw [show 1+p.2 i = 1 by nlinarith [hp i],one_smul]
  refine ⟨L p.1,hn _,small,(gram _ _ _).1.mpr ⟨Equiv.refl _,fun i j => ?_⟩⟩
  rw [h,e,e];rfl


private def Paired (X Y : Points n) := ∀ (Q : O) (σ : Equiv.Perm (Fin n)),
  (∀ i, X (σ i) = Q (X i)) ↔ (∀ i, Y (σ i) = Q (Y i))

private lemma perm {Y : Points n} (c : Configuration Y) (Q : O) :
    Preserves Y Q ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, Y (σ i) = Q (Y i) := by
  constructor
  · intro h
    have ex (i) : ∃ j, Y j = Q (Y i) := by
      change Q (Y i) ∈ Set.range Y
      rw [← h]
      exact ⟨Y i,⟨i,rfl⟩,rfl⟩
    choose σ hσ using ex
    have inj : Function.Injective σ := by
      intro i j e
      exact c.1 (Q.injective (by rw [← hσ,e,hσ]))
    exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨inj,rfl⟩),hσ⟩
  · rintro ⟨σ,hσ⟩
    ext y
    constructor
    · rintro ⟨x,⟨j,rfl⟩,rfl⟩
      exact ⟨σ j,hσ j⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact ⟨_,⟨j,rfl⟩,(hσ j).symm⟩

private lemma group_eq {Y : Points n} (cx : Configuration X) (cy : Configuration Y)
    (pair : Paired X Y) (R : O) :
    FullGroup (fun i => R (X i)) = FullGroup (fun i => R (Y i)) := by
  have conj (Z : Points n) (c : Configuration Z) (Q : O) :
      Preserves (fun i => R (Z i)) Q ↔ Preserves Z (R.trans (Q.trans R.symm)) := by
    have conf : Configuration (fun i => R (Z i)) :=
      ⟨R.injective.comp c.1,fun i => (R.norm_map _).trans (c.2 _)⟩
    rw [perm conf,perm c]
    exact exists_congr fun σ => forall_congr' fun i => R.eq_symm_apply.symm
  ext g
  simp only [FullGroup,Set.mem_ofPred_eq]
  refine and_congr_right ?_
  rintro ⟨Q,rfl⟩
  rw [conj _ cx,conj _ cy,perm cx,perm cy]
  exact exists_congr (pair _)

private def block (X : Points n) (i : Fin n) : Set (Fin n) :=
  {j | ∃ Q : O, ∃ σ : Equiv.Perm (Fin n), (∀ k, X (σ k) = Q (X k)) ∧ σ i = j}

private lemma image (cx : Configuration X) (i) :
    orbit (FullGroup X) (X i) = X '' block X i := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨Q,rfl⟩,h⟩,rfl⟩
    obtain ⟨σ,s⟩ := (perm cx Q).mp h
    exact ⟨σ i,⟨Q,σ,s,rfl⟩,s i⟩
  · rintro ⟨_,⟨Q,σ,s,rfl⟩,rfl⟩
    exact ⟨Q,⟨⟨Q,rfl⟩,(perm cx Q).mpr ⟨σ,s⟩⟩,(s i).symm⟩

private lemma transport {Y : Points n} {G L} (cx : Configuration X) (cy : Configuration Y)
    (pair : Paired X Y) (hx : HasType X G L) : HasType Y G L := by
  obtain ⟨⟨R,g⟩,p,hp,cov⟩ := hx
  refine ⟨⟨R,(group_eq cx cy pair R).symm.trans g⟩,?_⟩
  have eq (i) : block X i = block Y i := by
    ext j
    exact exists_congr fun Q => exists_congr fun σ => and_congr_left' (pair Q σ)
  choose a ha using (show ∀ i, ∃ j, X j = p i from fun i => (hp i).1)
  refine ⟨fun i => Y (a i),fun i => ⟨⟨a i,rfl⟩,?_⟩,?_⟩
  · have e := (hp i).2
    rw [← ha,image cx,eq,Set.ncard_image_of_injective _ cx.1] at e
    rwa [image cy,Set.ncard_image_of_injective _ cy.1]
  · rintro _ ⟨j,rfl⟩
    apply (existsUnique_congr _).mp (cov (X j) ⟨j,rfl⟩)
    intro i
    have mem {Z : Points n} (c : Configuration Z) (s : Set (Fin n)) :
        Z j ∈ Z '' s ↔ j ∈ s := by
      constructor
      · rintro ⟨k,hk,e⟩
        rwa [← c.1 e]
      · exact fun h => ⟨j,h,rfl⟩
    rw [← ha,image cx,image cy,eq,mem cx,mem cy]


private lemma rank_open (rk : FullRank X) : ∀ᶠ Y in 𝓝 X, FullRank Y := by
  let φ : Points n →ₗ[ℝ] E →L[ℝ] Vec n :=
    { toFun := fun Y => LinearMap.toContinuousLinearMap
        { toFun := fun v i => ⟪Y i,v⟫
          map_add' := by intro v w;funext i;exact inner_add_right _ _ _
          map_smul' := by intro c v;funext i;exact real_inner_smul_right _ _ _ }
      map_add' := by
        intro Y Z
        ext v i
        exact inner_add_left (Y i) (Z i) v
      map_smul' := by
        intro c Y
        ext v i
        exact real_inner_smul_left (Y i) v c }
  have inj : Function.Injective (φ X) := by
    intro x y eq
    have h : ∀ z : E, ⟪z,x-y⟫ = 0 := by
      intro z
      have hx : z ∈ Submodule.span ℝ (Set.range X) := by rw [rk];exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i,rfl⟩ := ha
        rw [inner_sub_right]
        exact sub_eq_zero.mpr (congrFun eq i)
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
      | smul c a _ ha => rw [real_inner_smul_left,ha,mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (h _))
  have ev : ∀ᶠ Y in 𝓝 X, Function.Injective (φ Y) :=
    φ.continuous_of_finiteDimensional.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem inj)
  filter_upwards [ev] with Y h
  unfold FullRank
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  change x = 0
  apply h
  rw [map_zero]
  exact funext fun i => hx _ (Submodule.subset_span ⟨i,rfl⟩)

private lemma rank_control (rk : FullRank X) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ Q : O, (∀ i, dist (Q (X i)) (X i) < ε) →
      ∀ x, ‖x‖ = 1 → dist (Q x) x < r := by
  let T : (E →L[ℝ] E) →ₗ[ℝ] Points n :=
    { toFun := fun A i => A (X i)
      map_add' := by intro A B;rfl
      map_smul' := by intro c A;rfl }
  have inj : Function.Injective T := fun _ _ e => determined rk (congrFun e)
  obtain ⟨S,hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have ev : ∀ᶠ Y in 𝓝 (0:Points n), ‖S Y‖ < r :=
    S.continuous_of_finiteDimensional.norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using hr))
  obtain ⟨ε,pos,small⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨ε,pos,?_⟩
  intro Q h x hx
  let B := Q.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E
  have tiny : dist (T B) 0 < ε := by
    apply (dist_pi_lt_iff pos).mpr
    intro i
    rw [Pi.zero_apply,dist_zero_right]
    change ‖Q (X i) - X i‖ < ε
    rw [← dist_eq_norm];exact h i
  have t := small tiny
  have e : S (T B) = B := DFunLike.congr_fun hS B
  rw [e] at t
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (B.le_opNorm x) (by simpa only [hx,mul_one] using t)


private def isPair (X : Points n) (Q : O) (σ : Equiv.Perm (Fin n)) :=
  ∀ i, X (σ i) = Q (X i)

private def agrees (Y Z : Points n) (σ : Equiv.Perm (Fin n)) :=
  ∀ i j, ⟪Y (σ i),Y (σ j)⟫ = ⟪Z i,Z j⟫

private lemma diagonal (X : Points n) : agrees X X (Equiv.refl _) := fun _ _ => rfl

private lemma no_extra (hM101 : M101) (X : Points n) :
    ∀ᶠ P : Points n × Points n in 𝓝 (X,X), ∀ σ : Equiv.Perm (Fin n),
      agrees P.1 P.2 σ → ∃ Q : O, isPair X Q σ := by
  rw [eventually_all]
  intro σ
  by_cases h : agrees X X σ
  · obtain ⟨Q,t⟩ := (hM101 n X X).2 σ (fun i j => (h i j).symm)
    exact Eventually.of_forall fun _ _ => ⟨Q.symm,fun i => (Q.symm_apply_eq.mpr (t i)).symm⟩
  unfold agrees at h
  push Not at h
  obtain ⟨i,j,ne⟩ := h
  have f : Continuous fun P : Points n × Points n => ⟪P.1 (σ i),P.1 (σ j)⟫ := by fun_prop
  have g : Continuous fun P : Points n × Points n => ⟪P.2 i,P.2 j⟫ := by fun_prop
  exact ((isClosed_eq f g).isOpen_compl.eventually_mem ne).mono fun P nne e => (nne (e i j)).elim

private lemma act {v : Points n} (nv : normalSlice X v)
    {Q : O} {σ : Equiv.Perm (Fin n)} (m : isPair X Q σ) :
    let w := fun i => Q.symm (v (σ i))
    normalSlice X w ∧ ‖w‖ = ‖v‖ ∧
    ∀ i, onSlice X w i = Q.symm (onSlice X v (σ i)) := by
  let w := fun i => Q.symm (v (σ i))
  have qw (i) : Q (w i) = v (σ i) := Q.apply_symm_apply _
  have nw (i) : ‖w i‖ = ‖v (σ i)‖ := Q.symm.norm_map _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    change ⟪X i,w i⟫ = 0
    rw [← Q.inner_map_map,qw,← m,nv.1]
  · rintro z ⟨A,hA,eA⟩
    let B : E →ₗ[ℝ] E :=
      Q.toLinearEquiv.toLinearMap.comp (A.comp Q.symm.toLinearEquiv.toLinearMap)
    have b (x) : B x = Q (A (Q.symm x)) := rfl
    have skewB (x y) : ⟪B x,y⟫ + ⟪x,B y⟫ = 0 := by
      rw [← Q.symm.inner_map_map (B x), ← Q.symm.inner_map_map x,b,b,
        Q.symm_apply_apply,Q.symm_apply_apply,hA]
    have zero := nv.2 (fun i => B (X i)) ⟨B,skewB,fun i => rfl⟩
    rw [← zero,← Equiv.sum_comp σ (fun i => ⟪v i,B (X i)⟫)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change ⟪w i,z i⟫ = ⟪v (σ i),B (X (σ i))⟫
    rw [← Q.inner_map_map (w i),qw,eA,b,m,Q.symm_apply_apply]
  · change ‖w‖ = _
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (nw i).trans_le (norm_le_pi_norm v _)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [← nw]
      exact norm_le_pi_norm _ _
  · intro i
    change onSlice X w i = _
    simp only [onSlice,sphericalPath,nw,m i,map_add,map_smul,Q.symm_apply_apply]
    rfl

private lemma equivariant {v : Points n} (hv : fixedSlice X v) {Q : O}
    {σ : Equiv.Perm (Fin n)} (m : isPair X Q σ) : isPair (onSlice X v) Q σ := by
  intro i
  simp only [onSlice,sphericalPath,m i,hv.2 Q σ m,Q.norm_map,map_add,map_smul]



private lemma thin (c : Configuration X) (inj : Function.Injective L)
    (range : Set.range L = {v | normalSlice X v}) {r d : ℝ} (r0 : 0 < r) (d0 : 0 < d) :
    ∃ b > 0, ∀ v, normalSlice X v → ‖v‖ < b →
      dist (onSlice X v) X < d ∧ ∃ a, L a = v ∧ ‖a‖ < r := by
  obtain ⟨B,hB⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have co := (slice_cont c range).comp B.continuous_of_finiteDimensional
  have small : ∀ᶠ v in 𝓝 (0:Points _), dist (onSlice X (L (B v))) X < d :=
    (co.continuousAt.tendsto.eventually (p := fun z => dist z X < d)
      (by
        simp only [Function.comp_apply,map_zero]
        have z : onSlice X 0 = X := by funext i;simp [onSlice,sphericalPath]
        rw [z]
        exact Metric.ball_mem_nhds X d0))
  have tiny : ∀ᶠ v in 𝓝 (0:Points _), ‖B v‖ < r :=
    B.continuous_of_finiteDimensional.norm.continuousAt.eventually (gt_mem_nhds (by simpa using r0))
  obtain ⟨b,pos,close⟩ := Metric.eventually_nhds_iff.mp (small.and tiny)
  refine ⟨b,pos,?_⟩
  intro v hv bv
  obtain ⟨a,rfl⟩ := (show v ∈ Set.range L by rw [range];exact hv)
  have h := close (by rwa [dist_zero_right] : dist (L a) 0 < b)
  rw [show B (L a) = a from DFunLike.congr_fun hB a] at h
  exact ⟨h.1,a,rfl,h.2⟩

private def chart (X : Points n) (L : Vec k →ₗ[ℝ] Points n) (R D : ℝ) : Prop :=
  ∀ Y : Points n, Configuration Y → dist X Y < D →
    ∃! p : O × Vec k, ‖p.2‖ < R ∧ (∀ x, ‖x‖ = 1 → dist (p.1 x) x < R) ∧
      ∀ i, Y i = p.1 (onSlice X (L p.2) i)

set_option maxHeartbeats 700000 in
private lemma rigidity (gram : M101) (c : Configuration X) (rk : FullRank X)
    (inj : Function.Injective L) (range : Set.range L = {v | normalSlice X v})
    {R D : ℝ} (r0 : 0 < R) (d0 : 0 < D) (localChart : chart X L R D)
    {ε : ℝ} (ε0 : 0 < ε) :
    ∃ r > 0, (∀ v, normalSlice X v → ‖v‖ < r →
      Configuration (onSlice X v) ∧ FullRank (onSlice X v) ∧ dist X (onSlice X v) < ε) ∧
    ∀ v w, normalSlice X v → normalSlice X w → ‖v‖ < r → ‖w‖ < r →
      ∀ σ, agrees (onSlice X v) (onSlice X w) σ →
      (∃ Q, isPair X Q σ) ∧ ∀ Q, isPair X Q σ → ∀ i, v (σ i) = Q (w i) := by
  obtain ⟨a,ha,ctrl⟩ := rank_control rk r0
  obtain ⟨d,hd,no⟩ := Metric.eventually_nhds_iff.mp (no_extra gram X)
  have ev : ∀ᶠ Y in 𝓝 X, Function.Injective Y := by
    have e : ∀ᶠ Y in 𝓝 X, ∀ i j, i ≠ j → Y i ≠ Y j := by
      simp only [eventually_all]
      intro i j ne
      have closed : IsClosed {Y : Points n | Y i = Y j} :=
        isClosed_eq (continuous_apply i) (continuous_apply j)
      exact closed.isOpen_compl.eventually_mem (show X ∈ {Y : Points n | Y i = Y j}ᶜ from c.1.ne ne)
    exact e.mono fun Y h _ _ he => Classical.byContradiction fun hn => h _ _ hn he
  obtain ⟨b,hb,reg⟩ := Metric.eventually_nhds_iff.mp (ev.and (rank_open rk))
  let t := min b (min ε (min D (min d (a/2))))
  have t0 : 0 < t := by simp only [t,lt_min_iff];exact ⟨hb,ε0,d0,hd,half_pos ha⟩
  obtain ⟨r,hr,shrink⟩ := thin c inj range r0 t0
  have info {v} (hv : normalSlice X v) (bv : ‖v‖ < r) :
      Configuration (onSlice X v) ∧ FullRank (onSlice X v) ∧
      dist X (onSlice X v) < ε ∧ dist X (onSlice X v) < D ∧
      dist (onSlice X v) X < d ∧ dist (onSlice X v) X < a/2 := by
    have e := (shrink _ hv bv).1
    simp only [t,lt_min_iff] at e
    obtain ⟨i,g⟩ := reg e.1
    rw [dist_comm X]
    exact ⟨⟨i,unit_slice c hv.1⟩,g,e.2⟩
  have localEq {v w} (hv : normalSlice X v) (hw : normalSlice X w)
      (bv : ‖v‖ < r) (bw : ‖w‖ < r)
      (same : ∀ i j, ⟪onSlice X v i,onSlice X v j⟫ = ⟪onSlice X w i,onSlice X w j⟫) :
      v = w := by
    obtain ⟨T,hT⟩ := (gram _ _ _).2 (Equiv.refl _) same
    have f (i) : onSlice X v i = T (onSlice X w i) := hT i
    have small (i) : dist (T (X i)) (X i) < a := by
      have lv := (dist_pi_lt_iff (half_pos ha)).mp (info hv bv).2.2.2.2.2 i
      have lw := (dist_pi_lt_iff (half_pos ha)).mp (info hw bw).2.2.2.2.2 i
      apply lt_of_le_of_lt (dist_triangle _ (onSlice X v i) _)
      rw [f,T.isometry.dist_eq,dist_comm (X i),← f]
      linarith
    obtain ⟨p,ep,sp⟩ := (shrink _ hv bv).2
    obtain ⟨q,eq,sq⟩ := (shrink _ hw bw).2
    have unique := localChart _ (info hv bv).1 (info hv bv).2.2.2.1
    have e : (LinearIsometryEquiv.refl ℝ E,p) = (T,q) :=
      unique.unique ⟨sp,fun x _ => by simpa using r0,by simp [ep]⟩
        ⟨sq,ctrl T small,by simpa [eq] using f⟩
    exact ep.symm.trans ((congrArg L (congrArg Prod.snd e)).trans eq)
  refine ⟨r,hr,fun v hv bv => ⟨(info hv bv).1,(info hv bv).2.1,(info hv bv).2.2.1⟩,?_⟩
  intro v w hv hw bv bw σ same
  have close : dist (onSlice X v,onSlice X w) (X,X) < d :=
    (max_lt_iff.mpr ⟨(info hv bv).2.2.2.2.1,(info hw bw).2.2.2.2.1⟩)
  refine ⟨no close σ same,?_⟩
  intro Q m
  obtain ⟨norm,eq,h⟩ := act hv m
  have ew := localEq norm hw (eq.trans_lt bv) bw (fun i j => by
    rw [h,h,Q.symm.inner_map_map,same])
  intro i
  exact Q.symm_apply_eq.mp (congrFun ew i)

end M501Proof

open M501Proof

theorem verifiedM501 (hM101 : M101) (hM102 : M102) (hM110 : M110) (hM130 : M130) : M501 := by
  intro n X G L c rk ty
  obtain ⟨B,R,D,inj,range,r0,d0,localChart⟩ := hM130 n X c rk
  obtain ⟨ε,ε0,stable⟩ := hM110 n X G L c rk ty
  obtain ⟨r,hr,good,rigid⟩ := rigidity hM101 c rk inj range r0 d0 localChart ε0
  obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp (reach c hM101 range r hr)
  refine ⟨r,δ,hr,hδ,?_,?_⟩
  · intro v fix bv
    let Y := onSlice X v
    obtain ⟨cy,ry,_⟩ := good v fix.1 bv
    refine ⟨cy,transport c cy ?_ ty⟩
    intro Q σ
    refine ⟨equivariant fix,?_⟩
    intro m
    have gram : agrees Y Y σ := by
      intro i j
      unfold Y
      rw [m,m,Q.inner_map_map]
    obtain ⟨A,hA⟩ := (rigid v v fix.1 fix.1 bv bv σ gram).1
    have e : A = Q := hM102.2 n Y ry A Q fun i =>
      (equivariant fix hA i).symm.trans (m i)
    exact e ▸ hA
  · intro Y cy tyY close
    obtain ⟨Q,σ,h⟩ := (shape_dist_le_iff X Y dist_nonneg).mp (le_refl _)
    let Z := fun i => Q (Y (σ i))
    have eq : shape Z = shape Y := (shape_eq_iff _ _).mpr ⟨Q,σ,fun _ => rfl⟩
    have cz : Configuration Z :=
      ⟨Q.injective.comp (cy.1.comp σ.injective),fun i => (Q.norm_map _).trans (cy.2 _)⟩
    have d : dist Z X < δ := by
      rw [dist_comm]
      exact (dist_pi_lt_iff hδ).mpr fun i => (dist_eq_norm _ _).trans_lt ((h i).trans_lt close)
    obtain ⟨v,hv,bv,ev⟩ := near d cz
    have form : shape Y = shape (onSlice X v) := eq.symm.trans ev
    obtain ⟨conf,rank,small⟩ := good v hv bv
    have tv := (hM102.1 n _ _ form G L).mp tyY
    have fixed : fixedSlice X v := by
      refine ⟨hv,?_⟩
      intro A τ ht
      have symm : agrees (onSlice X v) (onSlice X v) τ :=
        (stable _ conf rank tv small τ).mpr (fun i j => by rw [ht,ht,A.inner_map_map])
      exact (rigid v v hv hv bv bv τ symm).2 A ht
    refine ⟨v,⟨fixed,bv,form⟩,?_⟩
    rintro w ⟨hw,bw,ew⟩
    obtain ⟨τ,hτ⟩ := (hM101 n _ _).1.mp (form.symm.trans ew)
    obtain ⟨⟨A,hA⟩,unique⟩ := rigid w v hw.1 hv bw bv τ (fun i j => (hτ i j).symm)
    funext i
    exact A.injective ((hw.2 A τ hA i).symm.trans (unique A hA i))

end Sphere.Proofs
