import SphereTasks.Part1B
import SphereTasks.Part8C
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
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
open Filter Topology

namespace M854Proof

variable {n m : ℕ} {X : Points n}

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

private lemma skew_rep (rk : FullRank X) {v : Points n} (tv : Tangent X v)
    (zero : edgeVelocity X v = 0) : ∃ A : skew, ∀ i, A.val (X i) = v i := by
  let R (x y : E) := ∀ i, ⟪y,X i⟫ + ⟪x,v i⟫ = 0
  have base (i) : R (X i) (v i) := by
    intro j
    rcases lt_trichotomy i j with h|h|h
    · exact congrFun zero ⟨(i,j),h⟩
    · subst j
      rw [real_inner_comm,tv,add_zero]
    · rw [real_inner_comm,real_inner_comm (v j),add_comm]
      exact congrFun zero ⟨(j,i),h⟩
  have existsR (x : E) : ∃ y, R x y := by
    have hx : x ∈ Submodule.span ℝ (Set.range X) := by rw [rk];exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨v i,base i⟩
    | zero => exact ⟨0,fun i => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,fun i => by simp only [inner_add_left];linarith [ha i,hb i]⟩
    | smul k x _ hx =>
      obtain ⟨a,ha⟩ := hx
      exact ⟨k • a,fun i => by rw [real_inner_smul_left,real_inner_smul_left,← mul_add,ha,mul_zero]⟩
  have unique {x y z} (hy : R x y) (hz : R x z) : y = z := by
    have ortho (w : E) : ⟪y-z,w⟫ = 0 := by
      have hw : w ∈ Submodule.span ℝ (Set.range X) := by rw [rk];exact Submodule.mem_top
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i,rfl⟩ := hw
        rw [inner_sub_left]
        linarith [hy i,hz i]
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
      | smul k a _ ha => rw [real_inner_smul_right,ha,mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (ortho _))
  choose f hf using existsR
  let T : E →ₗ[ℝ] E :=
    { toFun := f
      map_add' := fun x y => unique (hf _) (fun i => by
        simp only [inner_add_left];linarith [hf x i,hf y i])
      map_smul' := fun k x => unique (hf _) (fun i => by
        simp only [RingHom.id_apply,real_inner_smul_left,← mul_add,hf x i,mul_zero]) }
  have hit (i) : T (X i) = v i := unique (hf _) (base i)
  have ht : T.toContinuousLinearMap ∈ skew := by
    intro x y
    change ⟪T x,y⟫ + ⟪x,T y⟫ = 0
    have hy : y ∈ Submodule.span ℝ (Set.range X) := by rw [rk];exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      rw [hit]
      exact hf x i
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,inner_add_right,inner_add_right]
      linarith
    | smul k a _ ha => rw [map_smul,real_inner_smul_right,real_inner_smul_right,← mul_add,ha,mul_zero]
  exact ⟨⟨_,ht⟩,hit⟩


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


private lemma same (X : Points n) (b : EdgeSpace n) :
    b ∈ edgeClasses X ↔ ∀ e f, gramEdges X e = gramEdges X f → b e = b f := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact fun _ _ _ => rfl
    | add x y _ _ hx hy =>
      intro e f eq
      simp only [Pi.add_apply,hx e f eq,hy e f eq]
    | smul k x _ hx =>
      intro e f eq
      simp only [Pi.smul_apply,hx e f eq]
  · exact fun h => Submodule.subset_span h

abbrev Test (n : ℕ) := Vec n × (ChordIndex n → ChordIndex n → ℝ)

noncomputable def lin (X : Points n) : Points n →ₗ[ℝ] Points n →ₗ[ℝ] Test n :=
  LinearMap.mk₂ ℝ (fun Y v =>
    (fun i => ⟪Y i,v i⟫,fun e f => if gramEdges X e = gramEdges X f then
      edgeVelocity Y v e - edgeVelocity Y v f else 0))
    (by
      intro Y Z v
      apply Prod.ext
      · funext i;exact inner_add_left _ _ _
      · funext i j; simp only [Prod.snd_add,Pi.add_apply,edgeVelocity,edgeD,inner_add_left,inner_add_right]
        split <;> ring)
    (by
      intro c Y v
      apply Prod.ext
      · funext i;exact real_inner_smul_left _ _ _
      · funext i j
        change _ = c * (if gramEdges X i = gramEdges X j then
          edgeVelocity Y v i - edgeVelocity Y v j else 0)
        simp only [Pi.smul_apply,edgeVelocity,edgeD,real_inner_smul_left,real_inner_smul_right]
        split <;> ring)
    (by
      intro Y v w
      apply Prod.ext
      · funext i;exact inner_add_right _ _ _
      · funext i j; simp only [Prod.snd_add,Pi.add_apply,edgeVelocity,edgeD,inner_add_left,inner_add_right]
        split <;> ring)
    (by
      intro c Y v
      apply Prod.ext
      · funext i;exact real_inner_smul_right _ _ _
      · funext i j
        change _ = c * (if gramEdges X i = gramEdges X j then
          edgeVelocity Y v i - edgeVelocity Y v j else 0)
        simp only [Pi.smul_apply,edgeVelocity,edgeD,real_inner_smul_left,real_inner_smul_right]
        split <;> ring)

private lemma kernel (X Z v : Points n) :
    lin X Z v = 0 ↔ Tangent Z v ∧ edgeVelocity Z v ∈ edgeClasses X := by
  rw [same]
  constructor
  · intro h
    refine ⟨fun i => congrFun (congrArg Prod.fst h) i,?_⟩
    intro e f he
    have t := congrFun (congrFun (congrArg Prod.snd h) e) f
    change (if gramEdges X e = gramEdges X f then edgeVelocity Z v e - edgeVelocity Z v f else 0) = 0 at t
    rwa [ite_eq_left he, sub_eq_zero] at t
  · rintro ⟨t,b⟩
    apply Prod.ext
    · exact funext t
    · funext e f
      change (if gramEdges X e = gramEdges X f then edgeVelocity Z v e - edgeVelocity Z v f else 0) = 0
      split
      · exact sub_eq_zero.mpr (b _ _ ‹_›)
      · rfl

set_option maxHeartbeats 480000 in
/-- Injectivity in the chosen complementary directions is open. The mean
    of two constraint points linearizes their quadratic difference exactly. -/
private lemma transverse {W : Submodule ℝ (Points n)}
    (hc : IsCompl (LinearMap.ker (lin X X)) W) :
    ∀ᶠ Z in 𝓝 X, ∀ w : W, lin X Z w = 0 → w = 0 := by
  let L : Points n →ₗ[ℝ] (W →L[ℝ] Test n) :=
    { toFun := fun Z => ((lin X Z).comp W.subtype).toContinuousLinearMap
      map_add' := by intro Y Z;ext w : 1;change lin X (Y+Z) _ = _;rw [map_add];rfl
      map_smul' := by intro c Z;ext w : 1;change lin X (c • Z) _ = _;rw [map_smul];rfl }
  have inj : Function.Injective (L X) := by
    intro u v eq
    have t : (u-v).val ∈ LinearMap.ker (lin X X) := by
      apply LinearMap.mem_ker.mpr
      change L X (u-v) = 0
      rw [map_sub,eq,sub_self]
    exact sub_eq_zero.mp (Subtype.ext (Submodule.disjoint_def.mp hc.disjoint _ t (u-v).property))
  have ev : ∀ᶠ Z in 𝓝 X, Function.Injective (L Z) :=
    L.continuous_of_finiteDimensional.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem inj)
  exact ev.mono fun Z h w e => h (show L Z w = L Z 0 from e.trans (map_zero _).symm)


variable {U : Set (Vec m)} {Y : Vec m → Points n} {a : Vec m} {f : Vec m → ℝ → ℝ}

private lemma decompose (hM852 : M852) (fam : edgeAnalyticFamily U Y f)
    (stable : stableGrouping U Y a) {v : Points n} (tv : Tangent (Y a) v)
    (cv : edgeVelocity (Y a) v ∈ edgeClasses (Y a)) :
    ∃ p : Vec m, ∃ A : skew, ∀ i, v i = fderiv ℝ Y a p i + A.val (Y a i) := by
  obtain ⟨ha,c,rk,_⟩ := fam.2.2.2 _ stable.1
  have mem : edgeVelocity (Y a) v ∈
      Set.range (fun p => fderiv ℝ (fun x => gramEdges (Y x)) a p) := by
    rw [(hM852 _ _ _ _ _ fam a stable).2]
    exact ⟨Submodule.subset_span ⟨v,tv,rfl⟩,cv⟩
  obtain ⟨p,hp⟩ := mem
  let w := fderiv ℝ Y a p
  let L := fun t : ℝ => a + t • p
  have l0 : L 0 = a := by simp [L]
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), L t ∈ U := by
    have d : ContinuousAt L 0 := (line a p).continuousAt
    exact d.eventually (fam.1.eventually_mem (by rw [l0];exact stable.1))
  have d (i) := hasDerivAt_pi.mp (along ha.differentiableAt p) i
  have tw (i) : ⟪Y a i,w i⟫ = 0 := by
    have g : HasDerivAt (fun t => ⟪Y (L t) i,Y (L t) i⟫) 0 0 :=
      (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
        (ev.mono fun t ht => by
          change ⟪Y (L t) i,Y (L t) i⟫ = 1
          rw [real_inner_self_eq_norm_sq,(fam.2.2.2 _ ht).2.1.2 i,one_pow])
    have e := ((d i).inner ℝ (d i)).unique g
    change ⟪Y (L 0) i,w i⟫ + ⟪w i,Y (L 0) i⟫ = 0 at e
    rw [l0,real_inner_comm (Y a i)] at e
    linarith
  have dv : edgeVelocity (Y a) w = edgeVelocity (Y a) v := by
    have hy : DifferentiableAt ℝ Y a := ha.differentiableAt
    have g : DifferentiableAt ℝ (fun x => gramEdges (Y x)) a :=
      differentiableAt_pi.mpr fun e =>
        (differentiableAt_pi.mp hy e.1.1).inner ℝ (differentiableAt_pi.mp hy e.1.2)
    refine Eq.trans ?_ hp
    funext e
    have de : HasDerivAt (fun t => gramEdges (Y (L t)) e)
        (edgeVelocity (Y a) w e) 0 := by
      have t := (d e.1.1).inner ℝ (d e.1.2)
      rw [zero_smul,add_zero,add_comm] at t
      exact t
    exact de.unique (hasDerivAt_pi.mp (along g p) e)
  obtain ⟨A,hA⟩ := skew_rep rk (v := v-w) (fun i => by
    rw [Pi.sub_apply,inner_sub_right,tv,tw,sub_self]) (by
      funext e
      have he := congrFun dv e
      simp only [edgeVelocity,edgeD,Pi.sub_apply,inner_sub_left,inner_sub_right,Pi.zero_apply] at *
      linarith)
  refine ⟨p,A,fun i => ?_⟩
  rw [hA,Pi.sub_apply]
  change _ = w i + _
  abel

private lemma integrate (fam : edgeAnalyticFamily U Y f)
    (stable : stableGrouping U Y a) {v : Points n} (p : Vec m) (A : skew)
    (e : ∀ i, v i = fderiv ℝ Y a p i + A.val (Y a i)) :
    ∃ γ : ℝ → Points n, γ 0 = Y a ∧ HasDerivAt γ v 0 ∧ ContDiffAt ℝ 2 γ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t) ∧ gramEdges (γ t) ∈ edgeClasses (Y a) := by
  have an := (fam.2.2.2 a stable.1).1
  let L := fun t : ℝ => a+t • p
  let R := fun t : ℝ => exp (t • A.val)
  let γ : ℝ → Points n := fun t i => R t (Y (L t) i)
  have l0 : L 0 = a := by simp [L]
  have r0 : R 0 = 1 := by unfold R;rw [zero_smul ℝ A.val,exp_zero]
  refine ⟨γ,by funext i;rw [show γ 0 i = R 0 (Y (L 0) i) from rfl,r0,l0];rfl,?_,?_,?_⟩
  · apply hasDerivAt_pi.mpr
    intro i
    have d : HasDerivAt R A.val 0 := by
      have r := hasDerivAt_exp_smul_const' A.val (0:ℝ)
      rw [zero_smul ℝ A.val,exp_zero,mul_one] at r
      exact r
    have dy : HasDerivAt (fun t => Y (L t) i) (fderiv ℝ Y a p i) 0 :=
      hasDerivAt_pi.mp (along an.differentiableAt p) i
    have r := d.clm_apply dy
    rw [r0,l0,add_comm] at r
    rw [e]
    exact r
  · have dl : ContDiffAt ℝ 2 L 0 := by unfold L;fun_prop
    have dr : ContDiffAt ℝ 2 R 0 :=
      (exp_analytic (𝕂 := ℝ) _).contDiffAt.comp 0
        (show ContDiffAt ℝ 2 (fun t : ℝ => t • A.val) 0 by fun_prop)
    have h0 : ContDiffAt ℝ 2 Y (L 0) := by rw [l0];exact an.contDiffAt
    exact contDiffAt_pi.mpr fun i => dr.clm_apply (contDiffAt_pi.mp (h0.comp _ dl) i)
  · have ev : ∀ᶠ t in 𝓝 (0:ℝ), L t ∈ U :=
      (line a p).continuousAt.eventually (fam.1.eventually_mem (by simp [stable.1]))
    filter_upwards [ev] with t ht
    have c := (fam.2.2.2 _ ht).2.1
    have inner (x y) : ⟪R t x,R t y⟫ = ⟪x,y⟫ := exp_inner (t • A) x y
    have norm (x) : ‖R t x‖ = ‖x‖ := by
      have sq := inner x x
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at sq
      nlinarith [norm_nonneg (R t x),norm_nonneg x]
    refine ⟨⟨?_,fun i => (norm _).trans (c.2 i)⟩,Submodule.subset_span ?_⟩
    · intro i j hij
      apply c.1
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [← norm,map_sub]
      change ‖γ t i - γ t j‖ = 0
      rw [hij,sub_self,norm_zero]
    · intro i j eq
      simp only [gramEdges,γ,inner]
      exact stable.2 i j eq _ ht


private lemma residual {Y w : Points n}
    (u : UnitPoints Y) (c : gramEdges Y ∈ edgeClasses X)
    (v : UnitPoints (Y+w)) (d : gramEdges (Y+w) ∈ edgeClasses X) :
    lin X (Y+(1/2:ℝ) • w) w = 0 := by
  apply (kernel _ _ _).mpr
  constructor
  · intro i
    have h := v i
    rw [Pi.add_apply] at h
    have z : ⟪Y i+w i,Y i+w i⟫ = ⟪Y i,Y i⟫ := by
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h,u i]
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm (Y i) (w i)] at z
    rw [Pi.add_apply,inner_add_left,Pi.smul_apply,real_inner_smul_left]
    linarith
  · have eq : edgeVelocity (Y+(1/2:ℝ) • w) w = gramEdges (Y+w) - gramEdges Y := by
      funext e
      simp only [edgeVelocity,gramEdges,edgeD,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
        inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [eq]
    exact Submodule.sub_mem _ d c

set_option maxHeartbeats 900000 in
private lemma localChart (hM852 : M852) (fam : edgeAnalyticFamily U Y f)
    (stable : stableGrouping U Y a) :
    ∀ᶠ Z in 𝓝 (Y a), Configuration Z → gramEdges Z ∈ edgeClasses (Y a) →
      ∃ b ∈ U, gramEdges (Y b) = gramEdges Z := by
  obtain ⟨W,hW⟩ := (LinearMap.ker (lin (Y a) (Y a))).exists_isCompl
  let q : Vec m × W := (a,0)
  let l := ContinuousLinearMap.fst ℝ (Vec m) W
  let r := W.subtypeL.comp (ContinuousLinearMap.snd ℝ (Vec m) W)
  let φ : Vec m × W → Points n := fun p => Y p.1 + p.2.val
  have eq : φ q = Y a := by simp [φ,q]
  let D : Vec m × W →L[ℝ] Points n := (fderiv ℝ Y a).comp l + r
  have hY := (fam.2.2.2 _ stable.1).1
  have dφ : HasStrictFDerivAt φ D q := by
    have dl : HasStrictFDerivAt l l q := by apply ContinuousLinearMap.hasStrictFDerivAt
    have dr : HasStrictFDerivAt r r q := by apply ContinuousLinearMap.hasStrictFDerivAt
    exact (hY.hasStrictFDerivAt.comp q dl).add dr
  have onto (v : Points n) : ∃ p, ∃ A : skew, ∀ i, v i = D p i + A.val (φ q i) := by
    obtain ⟨u,w,uv,_⟩ := Submodule.existsUnique_add_of_isCompl hW v
    obtain ⟨t,c⟩ := (kernel _ _ _).mp (LinearMap.mem_ker.mp u.property)
    obtain ⟨b,A,h⟩ := decompose hM852 fam stable t c
    refine ⟨(b,w),A,fun i => ?_⟩
    rw [eq,← uv,Pi.add_apply,h]
    change _ = (fderiv ℝ Y a b i + w.val i) + _
    abel
  let V : Set (Vec m × W) :=
    {p | p.1 ∈ U ∧ ∀ w : W, lin (Y a) (Y p.1 + (1/2:ℝ) • p.2.val) w = 0 → w = 0}
  have mem : V ∈ 𝓝 q := by
    have hl : ContinuousAt (fun p : Vec m × W => Y p.1) q :=
      hY.continuousAt.comp continuousAt_fst
    have hr : ContinuousAt (fun p : Vec m × W => (1/2:ℝ) • p.2.val) q := by fun_prop
    have hm : ContinuousAt (fun p : Vec m × W => Y p.1 + (1/2:ℝ) • p.2.val) q :=
      hl.add hr
    have t := hm.tendsto
    simp only [q,Submodule.coe_zero,smul_zero,add_zero] at t
    have hu : ∀ᶠ p : Vec m × W in 𝓝 q, p.1 ∈ U :=
      (continuousAt_fst (p := q)).eventually (fam.1.eventually_mem stable.1)
    exact hu.and (t.eventually (transverse hW))
  have got := cover dφ onto mem
  rw [eq] at got
  filter_upwards [got] with Z hz
  intro cZ gZ
  obtain ⟨⟨b,w⟩,⟨hb,inj⟩,gram⟩ := hz
  change b ∈ U at hb
  have edge : gramEdges (Y b + w.val) = gramEdges Z := funext fun e => (gram e.1.1 e.1.2).symm
  have unit : UnitPoints (Y b+w.val) := by
    intro i
    have hh : ⟪Z i,Z i⟫ = ⟪(Y b + w.val) i,(Y b + w.val) i⟫ := gram i i
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,cZ.2] at hh
    nlinarith [norm_nonneg ((Y b+w.val) i)]
  have c : gramEdges (Y b) ∈ edgeClasses (Y a) :=
    (same _ _).mpr fun e f ef => stable.2 e f ef b hb
  have w0 := inj w (residual (fam.2.2.2 _ hb).2.1.2 c unit (edge.symm ▸ gZ))
  rw [w0,Submodule.coe_zero,add_zero] at edge
  exact ⟨b,hb,edge⟩

end M854Proof

theorem verifiedM854 (hM852 : M852) (hM130 : M130) : M854 := by
  intro n m U Y f fam a stable
  refine ⟨M854Proof.localChart hM852 fam stable,?_⟩
  intro v tv cv
  obtain ⟨p,A,e⟩ := M854Proof.decompose hM852 fam stable tv cv
  exact M854Proof.integrate fam stable p A e

end Sphere.Proofs
