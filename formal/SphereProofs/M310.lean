import SphereTasks.Part1A
import SphereTasks.Part1B
import SphereTasks.Part3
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
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
open Filter Topology
open scoped ContDiff

namespace M310Proof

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
private lemma reach (c : Configuration X)
    (range : Set.range L = {v | normalSlice X v}) {U : Set (Vec k)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ Z in 𝓝 X, Configuration Z →
      ∃ p ∈ U, dGram Z = dGram (onSlice X (L p)) := by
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
  let V : Set P := {p | p.1 ∈ U ∧ ∀ i, 0 < 1+p.2 i}
  have mem : V ∈ 𝓝 (0:P) := by
    have small : ∀ᶠ p : P in 𝓝 0, p.1 ∈ U := (continuousAt_fst (p := (0:P))).eventually hU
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
  refine ⟨p.1,small,?_⟩
  funext i j
  rw [dGram,dGram,h,e,e]


variable {Z Y : Points 7}
open Real

private lemma prod (x y : E) : ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply,mul_comm]

private lemma frame (c : design7 Z) (x y : E) :
    (∑ i, ⟪x,Z i⟫ * ⟪y,Z i⟫) = 7/3*⟪x,y⟫ := by
  simp only [prod]
  calc
    _ = ∑ a, ∑ b, ∑ i, (x b * y a)*(Z i a * Z i b) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [← Finset.mul_sum,c.2.2,Nat.cast_ofNat,mul_ite,mul_zero,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma regular (c : design7 Z) : Configuration Z ∧ FullRank Z := by
  refine ⟨⟨?_,c.1⟩,?_⟩
  · intro i j eq
    by_contra ne
    let v := Z i
    have unit : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,c.1,one_pow]
    have first : ∑ k, ⟪v,Z k⟫ = 0 := by
      rw [← inner_sum,c.2.1,inner_zero_right]
    have second := frame c v v
    rw [unit] at second
    let f (k) := (⟪v,Z k⟫+2/5)^2
    have size : (∑ k, f k) = 7/3 + 7*(2/5)^2 := by
      have e (k) : f k = ⟪v,Z k⟫*⟪v,Z k⟫ + 4/5*⟪v,Z k⟫ + (2/5)^2 := by unfold f;ring
      simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,second,first,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
    have lo : ∑ k ∈ ({i,j} : Finset (Fin 7)), f k ≤ ∑ k, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair ne,size] at lo
    have h : ⟪v,Z i⟫ = 1 := unit
    unfold f at lo
    rw [← eq,h] at lo
    norm_num at lo
  · unfold FullRank
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply bot_unique
    intro x hx
    have z (i) : ⟪x,Z i⟫ = 0 := (real_inner_comm _ _).trans (hx _ (Submodule.subset_span ⟨i,rfl⟩))
    have e := frame c x x
    simp only [z,mul_zero,Finset.sum_const_zero] at e
    exact inner_self_eq_zero.mp (by linarith : ⟪x,x⟫ = 0)

private lemma transport (c : design7 Z) (Q : O) : design7 (Q ∘ Z) := by
  refine ⟨fun i => (Q.norm_map _).trans (c.1 _),?_,?_⟩
  · unfold Centered
    rw [show ∑ i, (Q ∘ Z) i = Q (∑ i,Z i) by rw [map_sum];rfl,c.2.1,map_zero]
  · intro a b
    let e := fun j : Fin 3 => (EuclideanSpace.single j 1 : E)
    have ip (j) (x : E) : ⟪Q.symm (e j),x⟫ = Q x j := by
      rw [← Q.inner_map_map,Q.apply_symm_apply]
      simp [e,EuclideanSpace.inner_single_left]
    have h := frame c (Q.symm (e a)) (Q.symm (e b))
    rw [Q.symm.inner_map_map] at h
    simp only [ip] at h
    simp only [Function.comp_apply,Nat.cast_ofNat]
    rw [h]
    by_cases t : a = b
    · simp [e,t]
    · simp [e,t,EuclideanSpace.inner_single_left]

private lemma closed : IsCompact {Z : Points 7 | design7 Z} := by
  have unit : IsCompact {Z : Points 7 | UnitPoints Z} := by
    simpa only [Metric.mem_sphere,dist_zero_right,UnitPoints] using
      isCompact_pi_infinite (fun _ : Fin 7 => isCompact_sphere (0:E) 1)
  have moment : IsClosed {Z : Points 7 | IsDesign2 Z} := by
    simp only [IsDesign2,Centered,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact isClosed_eq (by fun_prop) continuous_const
  exact unit.inter_right moment

private lemma gcont : Continuous (dGram : Points 7 → Gram7) := by
  unfold dGram
  fun_prop

private lemma labelCompact : IsCompact labeledDesigns := by
  have eq : labeledDesigns = dGram '' {Z : Points 7 | design7 Z} := by
    ext G
    exact exists_congr fun X => and_congr_right fun _ => eq_comm
  rw [eq]
  exact closed.image gcont


abbrev Dims := E × ℝ × ℝ × ℝ × ℝ × ℝ

noncomputable def moment2 (Y : Points 7) (i j : Fin 3) := ∑ k, Y k i * Y k j

noncomputable def selectFive (A : Form3) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (A 0 0,A 1 1,A 0 1,A 0 2,A 1 2)

noncomputable def data (Y : Points 7) : Dims :=
  (∑ i, Y i, selectFive (moment2 Y))

private lemma characterize (c : design7 Z) (u : UnitPoints Y) :
    data Y = data Z ↔ design7 Y := by
  have base (k l) : moment2 Z k l = if k = l then 7/3 else 0 := by
    simpa only [moment2,Nat.cast_ofNat] using c.2.2 k l
  have cen : ∑ i, Z i = 0 := c.2.1
  unfold data selectFive
  simp only [Prod.mk.injEq,base,cen]
  constructor
  · rintro ⟨a,e,f,g,h,k⟩
    have T : moment2 Y 0 0 + moment2 Y 1 1 + moment2 Y 2 2 = 7 := by
      unfold moment2
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      have z (i) : Y i 0*Y i 0 + Y i 1*Y i 1 + Y i 2*Y i 2 = 1 := by
        have eq : ⟪Y i,Y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,u,one_pow]
        rwa [prod,Fin.sum_univ_three] at eq
      simp [z]
    have symm (i j) : moment2 Y i j = moment2 Y j i := by
      unfold moment2; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    norm_num at e f g h k
    refine ⟨u,a,?_⟩
    intro i j
    change moment2 Y i j = _
    have e2 : moment2 Y 2 2 = 7/3 := by linarith
    fin_cases i <;> fin_cases j <;> norm_num
    · exact e
    · exact g
    · exact h
    · exact (symm 1 0).trans g
    · exact f
    · exact k
    · exact (symm 2 0).trans h
    · exact (symm 2 1).trans k
    · exact e2
  · intro cy
    have fy (k l) : moment2 Y k l = if k = l then 7/3 else 0 := by
      simpa only [moment2,Nat.cast_ofNat] using cy.2.2 k l
    simp [fy,show ∑ i, Y i = 0 from cy.2.1]

private lemma lift_five (v : Dims) :
    ∃ A : Form3, tracelessSym A ∧ (v.1,selectFive A) = v := by
  obtain ⟨u,a,b,x,y,z⟩ := v
  refine ⟨![![a,x,y],![x,b,z],![y,z,-a-b]],⟨?_,?_⟩,rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [Fin.sum_univ_three]
    change a + b + (-a-b) = 0
    ring

private lemma d_rot (c : design7 Z) (v : Points 7) (A : skew) :
    dSecond Z (fun i => v i - A.val (Z i)) = dSecond Z v := by
  let e := fun j : Fin 3 => (EuclideanSpace.single j 1 : E)
  have ip (j) (x : E) : ⟪e j,x⟫ = x j := by simp [e,EuclideanSpace.inner_single_left]
  have ha (j) (x) : A.val x j = -⟪A.val (e j),x⟫ := by
    have h := A.property (e j) x
    rw [ip] at h
    linarith
  funext a b
  have zero : ∑ i, (Z i a * A.val (Z i) b + A.val (Z i) a * Z i b) = 0 := by
    have e1 (i) := ip a (Z i)
    have e2 (i) := ip b (Z i)
    simp only [ha,← e1,← e2,mul_neg,neg_mul,Finset.sum_add_distrib,
      Finset.sum_neg_distrib,frame c]
    linarith [A.property (e a) (e b)]
  unfold dSecond
  calc
    _ = (∑ i, (Z i a * v i b + v i a * Z i b)) -
        ∑ i, (Z i a * A.val (Z i) b + A.val (Z i) a * Z i b) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.sub_apply]
      ring
    _ = _ := by rw [zero,sub_zero]

private lemma normal_lift (m : M309) (c : design7 Z) (b : Dims) :
    ∃ v : Points 7, normalSlice Z v ∧ (∑ i, v i,selectFive (dSecond Z v)) = b := by
  obtain ⟨A,s,hA⟩ := lift_five b
  obtain ⟨v,t,cv,dv⟩ := m Z c b.1 A s
  obtain ⟨B,hB⟩ := project Z v
  refine ⟨fun i => v i-B.val (Z i),⟨?_,?_⟩,?_⟩
  · intro i
    have h := B.property (Z i) (Z i)
    rw [real_inner_comm (Z i)] at h
    rw [inner_sub_right,t]
    linarith
  · rintro z ⟨D,hD,eq⟩
    simp only [eq]
    exact hB ⟨D.toContinuousLinearMap,hD⟩
  · rw [d_rot c,dv,Finset.sum_sub_distrib,cv,← map_sum,c.2.1,map_zero,sub_zero]
    exact hA


abbrev Coords := Vec 11

private def parametrized (Z : Points 7) (L : Coords →ₗ[ℝ] Points 7)
    (S : Coords → Points 7) : Prop :=
  S 0 = Z ∧ (∀ p, UnitPoints (S p)) ∧ ContDiffAt ℝ ω S 0 ∧
  (∀ p, HasDerivAt (fun t : ℝ => S (t • p)) (L p) 0) ∧
  ∀ U ∈ 𝓝 (0 : Coords), ∀ᶠ Y in 𝓝 Z, Configuration Y →
    ∃ p ∈ U, dGram Y = dGram (S p)

private lemma build (c : design7 Z) {L : Coords →ₗ[ℝ] Points 7}
    (range : Set.range L = {v | normalSlice Z v}) :
    parametrized Z L (fun p => onSlice Z (L p)) := by
  have hn (p) : normalSlice Z (L p) := by
    change L p ∈ {v | normalSlice Z v}
    rw [← range];exact ⟨p,rfl⟩
  let b (i : Fin 7) : Coords →L[ℝ] (E →L[ℝ] E) :=
    (gen (Z i)).comp ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap)
  have form (i) (p) : onSlice Z (L p) i = exp (b i p) (Z i) := by
    change _ = exp (gen (Z i) (L p i)) (Z i)
    rw [orbit_eq (c.1 i) ((hn p).1 i)]
    simp [onSlice,sphericalPath]
  refine ⟨by funext i; simp [onSlice,sphericalPath],fun p => unit_slice (regular c).1 (hn p).1,
    ?_,?_,fun _ h => reach (regular c).1 range h⟩
  · apply contDiffAt_pi.mpr
    intro i
    simp only [form]
    exact ((exp_analytic (𝕂 := ℝ) _).contDiffAt.comp 0
      (b i).contDiff.contDiffAt).clm_apply contDiffAt_const
  · intro p
    apply hasDerivAt_pi.mpr
    intro i
    have b0 : b i p (Z i) = L p i := by
      change gen (Z i) (L p i) _ = _
      rw [gen_apply,real_inner_self_eq_norm_sq,c.1,real_inner_comm,(hn p).1,
        one_pow,one_smul,zero_smul,sub_zero]
    have d := (hasDerivAt_exp_smul_const (b i p) (0:ℝ)).clm_apply (hasDerivAt_const 0 (Z i))
    rw [zero_smul ℝ (b i p),NormedSpace.exp_zero,one_mul,b0,map_zero,add_zero] at d
    simp only [form]
    simp only [map_smul]
    exact d

private lemma data_smooth : ContDiff ℝ ω data := by
  unfold data selectFive moment2
  fun_prop

private lemma gram_smooth : ContDiff ℝ ω (dGram : Points 7 → Gram7) := by
  unfold dGram
  simp only [prod]
  fun_prop

variable {S : Coords → Points 7}

private lemma differentiate {L : Coords →ₗ[ℝ] Points 7} (d : parametrized Z L S) (p : Coords) :
    fderiv ℝ (data ∘ S) 0 p = (∑ i, L p i,selectFive (dSecond Z (L p))) ∧
    fderiv ℝ (dGram ∘ S) 0 p = edgeD Z (L p) := by
  have ds := d.2.2.2.1 p
  have h (i) := hasDerivAt_pi.mp ds i
  have q (i) (j : Fin 3) :
      HasDerivAt (fun t : ℝ => S (t • p) i j) (L p i j) 0 :=
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (h i)
  have second (i j : Fin 3) :
      HasDerivAt (fun t : ℝ => moment2 (S (t • p)) i j) (dSecond Z (L p) i j) 0 := by
    refine HasDerivAt.fun_sum (A := fun k t => S (t • p) k i * S (t • p) k j)
      (A' := fun k => Z k i * L p k j + L p k i * Z k j) (fun k _ => ?_)
    have mul := (q k i).mul (q k j)
    rw [zero_smul,d.1,add_comm] at mul
    exact mul
  have dc := d.2.2.1
  constructor
  · have reg := data_smooth.contDiffAt.comp 0 dc
    have hd := along (reg.differentiableAt (by simp)) p
    simp only [zero_add] at hd
    refine hd.unique ?_
    have first : HasDerivAt (fun t : ℝ => ∑ i,S (t • p) i) (∑ i,L p i) 0 :=
      HasDerivAt.fun_sum (A := fun i t => S (t • p) i) fun i _ => h i
    exact first.prodMk ((second 0 0).prodMk ((second 1 1).prodMk
      ((second 0 1).prodMk ((second 0 2).prodMk (second 1 2)))))
  · have reg := gram_smooth.contDiffAt.comp 0 dc
    have hd := along (reg.differentiableAt (by simp)) p
    simp only [zero_add] at hd
    apply hd.unique
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have u := (h i).inner ℝ (h j)
    rw [zero_smul,d.1,add_comm] at u
    exact u


private lemma immersion {L : Coords →ₗ[ℝ] Points 7} (c : design7 Z)
    (m : M129) (d : parametrized Z L S) (inj : Function.Injective L)
    (range : Set.range L = {v | normalSlice Z v}) :
    Function.Injective (fderiv ℝ (dGram ∘ S) 0) := by
  have norm (p) : normalSlice Z (L p) := by
    change L p ∈ {v | normalSlice Z v}
    rw [← range];exact ⟨p,rfl⟩
  intro a b e
  let p := a-b
  have h : edgeD Z (L p) = 0 := by
    rw [← (differentiate d p).2]
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr e)
  obtain ⟨cz,rank⟩ := regular c
  have rot := (m _ _ _ cz rank (norm p).1).mp (fun i j _ => congrFun (congrFun h i) j)
  have sq := (norm p).2 _ rot
  simp only [real_inner_self_eq_norm_sq] at sq
  have z : L p = 0 := by
    funext i
    have lo : ‖L p i‖^2 ≤ 0 := by
      rw [← sq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖L p j‖) (Finset.mem_univ i)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (L p i)])
  exact sub_eq_zero.mp (inj (z.trans (map_zero L).symm))

private lemma rank_eight {L : Coords →ₗ[ℝ] Points 7} (c : design7 Z)
    (m : M309) (d : parametrized Z L S)
    (range : Set.range L = {v | normalSlice Z v}) :
    Function.Surjective (fderiv ℝ (data ∘ S) 0) := by
  intro b
  obtain ⟨v,hv,e⟩ := normal_lift m c b
  obtain ⟨p,rfl⟩ := (show v ∈ Set.range L by rw [range];exact hv)
  exact ⟨p,(differentiate d p).1.trans e⟩

set_option maxHeartbeats 620000 in
/-- Complete the eight moment coordinates by three linear functions
    of the *labeled* Gram matrix. -/
private lemma complete (D : Coords →L[ℝ] Dims) (G : Coords →L[ℝ] Gram7)
    (hd : Function.Surjective D) (hg : Function.Injective G) :
    ∃ R : Gram7 →L[ℝ] E, Function.Bijective (D.prod (R.comp G)) := by
  let K := LinearMap.ker D.toLinearMap
  have k : Module.finrank ℝ K = Module.finrank ℝ E := by
    have total := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hd,finrank_top] at total
    have n : Module.finrank ℝ Coords = 11 := by simp [Coords,Vec]
    have m : Module.finrank ℝ Dims = 8 := by simp [Dims,E,Module.finrank_prod]
    rw [n,m] at total
    have e : Module.finrank ℝ E = 3 := by simp [E]
    rw [e]
    exact show Module.finrank ℝ (LinearMap.ker D.toLinearMap) = 3 by omega
  let F := LinearEquiv.ofFinrankEq (R := ℝ) K E k
  let g := G.toLinearMap.comp K.subtype
  have ig : Function.Injective g := fun _ _ e => Subtype.ext (hg e)
  obtain ⟨B,e⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ig)
  let R : Gram7 →L[ℝ] E := (F.toLinearMap.comp B).toContinuousLinearMap
  have inv (x : K) : R (G x) = F x := congrArg F (DFunLike.congr_fun e x)
  let H := D.prod (R.comp G)
  have inj : Function.Injective H := by
    intro u v he
    have h : H (u-v) = 0 := (map_sub H _ _).trans (sub_eq_zero.mpr he)
    have hz : D (u-v) = 0 := congrArg Prod.fst h
    let z : K := ⟨u-v,LinearMap.mem_ker.mpr hz⟩
    have e0 : F z = 0 := (inv z).symm.trans (congrArg Prod.snd h)
    have z0 := F.injective (e0.trans (map_zero _).symm)
    exact sub_eq_zero.mp (congrArg Subtype.val z0)
  have dim : Module.finrank ℝ Coords = Module.finrank ℝ (Dims × E) := by
    simp [Coords,Vec,Dims,E,Module.finrank_prod]
  exact ⟨R,inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := H.toLinearMap) dim).mp inj⟩


/-- Transfer a neighborhood of a labeled representative to one in Gram
    space. The compact excluded part is taken modulo isometries only. -/
private lemma lift_near (m : M101) (Z : Points 7) (P : Gram7 → Prop)
    (close : ∀ᶠ Y in 𝓝 Z, design7 Y → P (dGram Y)) :
    ∀ᶠ G in 𝓝 (dGram Z), G ∈ labeledDesigns → P G := by
  obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp close
  let bad := {Y : Points 7 | ∀ Q : O, δ ≤ dist (Q ∘ Y) Z}
  have closedBad : IsClosed bad := by
    unfold bad
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro Q
    exact isClosed_le continuous_const
      ((continuous_pi fun i => Q.continuous.comp (continuous_apply i)).dist continuous_const)
  have excluded : dGram Z ∉ dGram '' ({Y | design7 Y} ∩ bad) := by
    rintro ⟨Y,⟨_,h⟩,e⟩
    obtain ⟨Q,s⟩ := (m _ Z Y).2 (Equiv.refl _) (fun i j => congrFun (congrFun e.symm i) j)
    have eq : Q ∘ Y = Z := funext fun i => (s i).symm
    have hh := h Q
    rw [eq,dist_self] at hh
    exact hδ.not_ge hh
  filter_upwards [((closed.inter_right closedBad).image gcont).isClosed.isOpen_compl.eventually_mem
    excluded] with G h
  rintro ⟨Y,cy,rfl⟩
  have nb : Y ∉ bad := fun b => h ⟨Y,⟨cy,b⟩,rfl⟩
  unfold bad at nb
  simp only [Set.mem_ofPred_eq,not_forall,not_le] at nb
  obtain ⟨Q,hQ⟩ := nb
  have e : dGram (Q ∘ Y) = dGram Y := by
    funext i j
    exact Q.inner_map_map _ _
  rw [← e]
  exact small hQ (transport cy Q)

private lemma transfer (m : M101) (c : design7 Z)
    (e : dGram Z = dGram Y) : design7 Y := by
  obtain ⟨Q,s⟩ := (m _ Y Z).2 (Equiv.refl _) (fun i j => congrFun (congrFun e.symm i) j)
  have eq : Q ∘ Z = Y := funext fun i => (s i).symm
  exact eq ▸ transport c Q


private lemma inverse_map (F : Coords → Dims × E) (A : Coords ≃L[ℝ] Dims × E)
    (s : ContDiffAt ℝ ω F 0) (h : HasFDerivAt F (A : Coords →L[ℝ] Dims × E) 0) :
    ∃ J : Dims × E → Coords, J (F 0) = 0 ∧ ContDiffAt ℝ ω J (F 0) ∧
      (∀ᶠ u in 𝓝 (F 0), F (J u) = u) ∧ ∀ᶠ p in 𝓝 0, J (F p) = p := by
  have strict := s.hasStrictFDerivAt h (by simp)
  let T := strict.toOpenPartialHomeomorph F
  have eq : T.symm (F 0) = 0 := strict.localInverse_apply_image
  refine ⟨T.symm,eq,?_,strict.eventually_right_inverse,strict.eventually_left_inverse⟩
  apply T.contDiffAt_symm (f₀' := A) strict.image_mem_toOpenPartialHomeomorph_target
  · rw [eq];exact h
  · rw [eq];exact s

set_option maxHeartbeats 580000 in
private lemma inverse_slice
    {L : Coords →ₗ[ℝ] Points 7} (d : parametrized Z L S)
    (R : Gram7 →L[ℝ] E)
    (h : Function.Bijective ((fderiv ℝ (data ∘ S) 0).prod
      (R.comp (fderiv ℝ (dGram ∘ S) 0)))) :
    ∃ J : Dims × E → Coords,
      J (data Z,R (dGram Z)) = 0 ∧ ContDiffAt ℝ ω J (data Z,R (dGram Z)) ∧
      (∀ᶠ u in 𝓝 (data Z,R (dGram Z)), (data (S (J u)),R (dGram (S (J u)))) = u) ∧
      ∀ᶠ p in 𝓝 0, J (data (S p),R (dGram (S p))) = p := by
  let D := fderiv ℝ (data ∘ S) 0
  let G := fderiv ℝ (dGram ∘ S) 0
  let A := (LinearEquiv.ofBijective (D.prod (R.comp G)).toLinearMap h).toContinuousLinearEquiv
  let F := fun p => (data (S p),R (dGram (S p)))
  have dc := data_smooth.comp_contDiffAt 0 d.2.2.1
  have gc := gram_smooth.comp_contDiffAt 0 d.2.2.1
  have sm : ContDiffAt ℝ ω F 0 := dc.prodMk (R.contDiff.comp_contDiffAt 0 gc)
  have der : HasFDerivAt F (A : Coords →L[ℝ] Dims × E) 0 := by
    have hD : HasFDerivAt (data ∘ S) D 0 := (dc.differentiableAt (by simp)).hasFDerivAt
    have hG : HasFDerivAt (dGram ∘ S) G 0 := (gc.differentiableAt (by simp)).hasFDerivAt
    have hR : HasFDerivAt R R ((dGram ∘ S) 0) := R.hasFDerivAt
    exact hD.prodMk (hR.comp _ hG)
  have ih := inverse_map F A sm der
  rw [show F 0 = (data Z,R (dGram Z)) by simp [F,d.1]] at ih
  exact ih

end M310Proof

open M310Proof

theorem verifiedM310 (hM309 : M309) (hM129 : M129) (hM130 : M130) (hM101 : M101) : M310 := by
  refine ⟨labelCompact,?_⟩
  rintro _ ⟨Z,c,rfl⟩
  obtain ⟨L,_,_,inj,range,_⟩ := hM130 _ Z (regular c).1 (regular c).2
  let S := fun p : Coords => onSlice Z (L p)
  have d : parametrized Z L S := build c range
  obtain ⟨R,h⟩ := complete _ _ (rank_eight c hM309 d range) (immersion c hM129 d inj range)
  obtain ⟨J,j0,sm,right,left⟩ := inverse_slice d R h
  let G := dGram Z
  let I := fun x : E => (data Z,x+R G)
  let p := fun x => dGram (S (J (I x)))
  let r := fun H : Gram7 => R H-R G
  have r0 : r G = 0 := sub_self _
  have i0 : I 0 = (data Z,R G) := by simp [I]
  have s0 : J (I 0) = 0 := by rw [i0];exact j0
  have p0 : p 0 = G := by unfold p;rw [s0,d.1]
  have smooth : ContDiffAt ℝ ω p 0 := by
    have e : ContDiffAt ℝ ω I 0 := by unfold I;fun_prop
    have j : ContDiffAt ℝ ω J (I 0) := by rw [i0];exact sm
    have y : ContDiffAt ℝ ω S (J (I 0)) := by rw [s0];exact d.2.2.1
    exact gram_smooth.comp_contDiffAt 0 (y.comp (f := J ∘ I) 0 (j.comp 0 e))
  have rr : ContDiff ℝ ∞ r := by unfold r;fun_prop
  have valid : ∀ᶠ x in 𝓝 (0:E), p x ∈ labeledDesigns ∧ r (p x) = x := by
    have e : Tendsto I (𝓝 0) (𝓝 (data Z,R (dGram Z))) := by
      rw [← i0]
      exact (show Continuous I by unfold I;fun_prop).continuousAt
    filter_upwards [e.eventually right] with x hx
    have y : data (S (J (I x))) = data Z := congrArg Prod.fst hx
    have z : R (p x) = x+R G := congrArg Prod.snd hx
    exact ⟨⟨_,(characterize c (d.2.1 _)).mp y,rfl⟩,by unfold r;rw [z,add_sub_cancel_right]⟩
  have localEq : ∀ᶠ H in 𝓝 G, H ∈ labeledDesigns → p (r H) = H := by
    apply lift_near hM101 Z (fun H => p (r H) = H)
    filter_upwards [d.2.2.2.2 _ left] with Y hy
    intro cy
    obtain ⟨u,hu,e⟩ := hy (regular cy).1
    have l : J (data (S u),R (dGram (S u))) = u := hu
    have mom : data (S u) = data Z := (characterize c (d.2.1 _)).mpr (transfer hM101 cy e)
    rw [mom] at l
    change dGram (S (J (data Z,R (dGram Y)-R G+R G))) = dGram Y
    rw [sub_add_cancel,e,l]
  obtain ⟨U,sub,op,zero⟩ := mem_nhds_iff.mp
    (valid.and (smooth.eventually (by simp)))
  obtain ⟨V,sv,ov,gv⟩ := mem_nhds_iff.mp
    (localEq.and (rr.continuous.continuousAt.eventually (op.eventually_mem
      (show r G ∈ U by rw [r0];exact zero))))
  let W := U ∩ p ⁻¹' V
  have su {x} (hx : x ∈ U) : ContDiffAt ℝ ∞ p x :=
    ((sub hx).2 : ContDiffAt ℝ ω p x).of_le le_top
  have wo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨xu,xv⟩
    exact inter_mem (op.mem_nhds xu) ((su xu).continuousAt (ov.mem_nhds xv))
  refine ⟨W,V,p,r,wo,ov,⟨zero,show p 0 ∈ V by rwa [p0]⟩,gv,p0,
    fun x hx => (su hx.1).contDiffWithinAt,rr.contDiffOn,?_,fun x hx => (sub hx.1).1.2⟩
  ext H
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx.2,(sub hx.1).1.1⟩
  · rintro ⟨hv,hd⟩
    have e := (sv hv).1 hd
    exact ⟨r H,⟨(sv hv).2,show p (r H) ∈ V by rwa [e]⟩,e⟩

end Sphere.Proofs
