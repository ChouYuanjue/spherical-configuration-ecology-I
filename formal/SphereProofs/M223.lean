import SphereTasks.Part2
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Analytic.Uniqueness

namespace Sphere.Proofs
open Sphere.Tasks
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal Topology

namespace M223Proof

section Linear

variable {ι ν : Type} [Fintype ι] [Fintype ν]

def active (w : ι → ℝ) := Finset.univ.filter (fun i => 0 < w i)

lemma mem_act {w : ι → ℝ} {i : ι} : i ∈ active w ↔ 0 < w i := by simp [active]

def mix (A : ι → ν → ℝ) (w : ι → ℝ) (j : ν) := ∑ i,w i * A i j

-- A free improvement variable is added to the usual slack columns.
-- Thus minimal support uses strictly fewer columns than equations.
lemma perturb (A : ι → ν → ℝ) (c : ν → ℝ) (w : ι → ℝ)
    (hc : ∀ (d : ι → ℝ) (l : ℝ), (∀ i, 0 ≤ d i) → 0 ≤ l →
      (∀ j, mix A d j = l * c j) → (∀ i, d i = 0) ∧ l = 0)
    (hsize : Fintype.card ν ≤ (active w).card) :
    ∃ (d : ι → ℝ) (l : ℝ), (∀ i, i ∉ active w → d i = 0) ∧ 0 ≤ l ∧
      (∀ j, mix A d j = l * c j) ∧ ∃ i, d i < 0 := by
  classical
  let S := active w
  let v : Option ↥S → (ν → ℝ) := fun o => o.elim (-c) (fun i => A i)
  have hdep : ¬ LinearIndependent ℝ v := by
    intro hi
    have he := hi.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_option,Fintype.card_coe,S] at he
    omega
  obtain ⟨u,hu,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have oriented : ∃ u : Option ↥S → ℝ, (∑ i,u i • v i) = 0 ∧ 0 ≤ u none ∧
      ∃ i, u i ≠ 0 := by
    rcases le_total 0 (u none) with h|h
    · exact ⟨u,hu,h,i,hi⟩
    · exact ⟨fun i => -u i,by simp only [neg_smul,Finset.sum_neg_distrib,hu,neg_zero],
        neg_nonneg.mpr h,i,neg_ne_zero.mpr hi⟩
  obtain ⟨z,hz,hn,k,hk⟩ := oriented
  let d (i : ι) : ℝ := if h : i ∈ S then z (some ⟨i,h⟩) else 0
  have dh (i : ι) (hi : i ∉ S) : d i = 0 := dite_eq_right hi
  have de (i : ↥S) : d i = z (some i) := by simp [d,i.property]
  have e (j : ν) : mix A d j = z none * c j := by
    rw [Fintype.sum_option] at hz
    have q := congrFun hz j
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,
      Option.elim_none,Option.elim_some,Pi.neg_apply,Pi.zero_apply] at q
    unfold mix
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [dh i hi,zero_mul]),
      ← Finset.sum_coe_sort S (fun i => d i*A i j)]
    simp only [de]
    linarith
  refine ⟨d,z none,dh,hn,e,?_⟩
  by_contra! hh
  obtain ⟨hd,h0⟩ := hc d _ hh hn e
  apply hk
  cases k with
  | none => exact h0
  | some k => exact (de k).symm.trans (hd k)

lemma descend (w d : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, i ∉ active w → d i = 0) (hn : ∃ i, d i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ w i + t*d i) ∧
      (active (fun i => w i + t*d i)).card < (active w).card := by
  classical
  let S := Finset.univ.filter (fun i => d i < 0)
  obtain ⟨i,hi⟩ := hn
  have hp : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨k,hk,hm⟩ := S.exists_min_image (fun j => w j / (-d j)) hp
  have hkn := (Finset.mem_filter.mp hk).2
  let t := w k / (-d k)
  have hk' : k ∈ active w := by
    by_contra h
    exact hkn.ne (hs k h)
  have ht : 0 < t := div_pos (mem_act.mp hk') (neg_pos.mpr hkn)
  refine ⟨t,ht,?_,Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro j
    rcases lt_or_ge (d j) 0 with h|h
    · have e := (le_div_iff₀ (neg_pos.mpr h)).mp
        (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      unfold t
      linarith
    · exact add_nonneg (hw j) (mul_nonneg ht.le h)
  · intro j hj
    by_contra hn
    have h := mem_act.mp hj
    simp only [hs j hn,mul_zero,add_zero] at h
    exact hn (mem_act.mpr h)
  · intro h
    have e := mem_act.mp (h hk')
    have he : t * (-d k) = w k := div_mul_cancel₀ _ (neg_pos.mpr hkn).ne'
    linarith

lemma sparse (A : ι → ν → ℝ) (c b : ν → ℝ)
    (hc : ∀ (d : ι → ℝ) (l : ℝ), (∀ i, 0 ≤ d i) → 0 ≤ l →
      (∀ j, mix A d j = l * c j) → (∀ i, d i = 0) ∧ l = 0)
    (hin : ∃ w, (∀ i, 0 ≤ w i) ∧ ∀ j, mix A w j = b j) :
    ∃ (w : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) ∧ 0 ≤ δ ∧
      (∀ j, mix A w j = b j + δ*c j) ∧ (active w).card < Fintype.card ν := by
  classical
  let R (k : ℕ) := ∃ (w : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) ∧ 0 ≤ δ ∧
      (∀ j, mix A w j = b j + δ*c j) ∧ (active w).card = k
  have hR : ∃ k, R k := by
    obtain ⟨w,hw,he⟩ := hin
    exact ⟨_,w,0,hw,le_rfl,by simpa using he,rfl⟩
  obtain ⟨w,δ,hw,hδ,he,hs⟩ := Nat.find_spec hR
  refine ⟨w,δ,hw,hδ,he,?_⟩
  by_contra! hsize
  obtain ⟨d,l,hd,hl,hde,hn⟩ := perturb A c w hc hsize
  obtain ⟨t,ht,hp,hc'⟩ := descend w d hw hd hn
  apply Nat.find_min hR (hc'.trans_eq hs)
  refine ⟨_,δ+t*l,hp,add_nonneg hδ (mul_nonneg ht.le hl),?_,rfl⟩
  intro j
  have hadd : mix A (fun i => w i + t*d i) j = mix A w j + t * mix A d j := by
    simp only [mix,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  rw [hadd,he,hde]
  ring

lemma grid [Nonempty ν] (B : ι → ν → ℝ) (r c : ν → ℝ)
    (hc : ∀ j, 0 < c j) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i,w i = 1)
    (he : ∀ j, r j ≤ mix B w j) :
    ∃ (p : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ p i) ∧ ∑ i,p i = 1 ∧ 0 ≤ δ ∧
      (∀ j, r j + δ * c j ≤ mix B p j) ∧
      (active p).card ≤ (Finset.univ.filter (fun j => mix B p j = r j + δ * c j)).card := by
  classical
  let A : ι ⊕ ν → Option ν → ℝ :=
    Sum.elim (fun i j => j.elim 1 (B i)) (fun i j => j.elim 0 (fun k => if i = k then -1 else 0))
  let C : Option ν → ℝ := fun j => j.elim 0 c
  let R : Option ν → ℝ := fun j => j.elim 1 r
  have ha (d : ι ⊕ ν → ℝ) : mix A d none = ∑ i,d (.inl i) := by
    simp [mix,Fintype.sum_sum_type,A]
  have hb (d : ι ⊕ ν → ℝ) (j : ν) :
      mix A d (some j) = mix B (fun i => d (.inl i)) j - d (.inr j) := by
    simp [mix,Fintype.sum_sum_type,A,mul_ite,sub_eq_add_neg]
  have valid (d : ι ⊕ ν → ℝ) (l : ℝ) (hd : ∀ i, 0 ≤ d i) (hl : 0 ≤ l)
      (he : ∀ j, mix A d j = l * C j) : (∀ i, d i = 0) ∧ l = 0 := by
    have h0 : ∑ i,d (.inl i) = 0 := by rw [← ha,he];simp [C]
    have hp (i : ι) : d (.inl i) = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => hd (.inl i))).mp h0 i (Finset.mem_univ _)
    have hq (j : ν) : -d (.inr j) = l*c j := by
      have h := he (some j)
      rw [hb] at h
      simpa [mix,hp,C] using h
    have hl0 : l = 0 := by
      by_contra h
      obtain ⟨j⟩ := ‹Nonempty ν›
      exact (not_lt.mpr (neg_nonpos.mpr (hd (.inr j))))
        ((mul_pos (lt_of_le_of_ne hl (Ne.symm h)) (hc j)).trans_eq (hq j).symm)
    refine ⟨?_,hl0⟩
    rintro (i|j)
    · exact hp i
    · simpa [hl0] using hq j
  have init : ∃ d, (∀ i, 0 ≤ d i) ∧ ∀ j, mix A d j = R j := by
    refine ⟨Sum.elim w (fun j => mix B w j - r j),?_,?_⟩
    · rintro (i|j)
      · exact hw i
      · exact sub_nonneg.mpr (he j)
    · rintro (_|j)
      · rw [ha];exact hm
      · rw [hb];simp [R]
  obtain ⟨d,δ,hd,hδ,hv,hs⟩ := sparse A C R valid init
  let p := fun i : ι => d (.inl i)
  let q := fun i : ν => d (.inr i)
  have eq (j : ν) : mix B p j - q j = r j + δ*c j := by
    have h := hv (some j)
    rw [hb] at h
    exact h
  refine ⟨p,δ,fun i => hd (.inl i),?_,hδ,?_,?_⟩
  · have h := hv none
    rw [ha] at h
    simpa [p,C,R] using h
  · intro j
    rw [← eq]
    exact sub_le_self _ (hd _)
  · have count : (active d).card = (active p).card + (active q).card := by
      have e {α : Type} [Fintype α] (w : α → ℝ) :
          (active w).card = ∑ i, if 0 < w i then (1:ℕ) else 0 := by simp [active]
      rw [e,e,e,Fintype.sum_sum_type]
    rw [count,Fintype.card_option] at hs
    have split := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => 0 < q j)
    change (active q).card + _ = _ at split
    rw [Finset.card_univ] at split
    refine le_trans (b := (Finset.univ.filter (fun j => ¬0 < q j)).card) (by omega) ?_
    apply Finset.card_le_card
    intro j hj
    have h : q j = 0 := le_antisymm (le_of_not_gt (Finset.mem_filter.mp hj).2) (hd _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [h,sub_zero] using eq j⟩

end Linear

section Barycenter

variable {T ν : Type} [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [Fintype ν]

lemma approx_finite {K : Set T} (hK : IsCompact K) {π : Measure T} (hπ : ProbOn K π)
    (f : T → ν → ℝ) (hf : Continuous f) (r : ν → ℝ)
    (he : ∀ j,r j < ∫ y,f y j ∂π) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → T) (w : ι → ℝ),
      (∀ i,Y i ∈ K) ∧ (∀ i,0 ≤ w i) ∧ (∑ i,w i) = 1 ∧
      ∀ j,r j ≤ mix (fun i => f (Y i)) w j := by
  classical
  have hprob : IsProbabilityMeasure π := ⟨hπ.1⟩
  have hae : ∀ᵐ y ∂π,y ∈ K := ae_iff.mpr hπ.2
  have hi : Integrable f π := by
    have h := hf.continuousOn.integrableOn_compact (μ := π) hK
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hae] at h
  let M := ∫ y,f y ∂π
  let C := convexHull ℝ (f '' K)
  have hm : M ∈ closure C := by
    by_contra h
    obtain ⟨L,c,hc,h'⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (f '' K)).closure isClosed_closure h
    have ht : L M ≤ c := by
      unfold M
      rw [← L.integral_comp_comm hi]
      have hle : ∀ᵐ y ∂π, L (f y) ≤ c :=
        hae.mono fun y hy => (hc _ (subset_closure
          (subset_convexHull ℝ _ (show f y ∈ f '' K from ⟨_,hy,rfl⟩)))).le
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono_ae (L.integrable_comp hi) (integrable_const c) hle
    exact h'.not_ge ht
  have openSet : IsOpen {x : ν → ℝ | ∀ j, r j < x j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have mem : M ∈ {x : ν → ℝ | ∀ j, r j < x j} := by
    intro j
    let L : (ν → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change r j < L (∫ y,f y ∂π)
    rw [← L.integral_comp_comm hi]
    exact he j
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hm _ openSet mem
  obtain ⟨ι,hι,w,z,hw,hs,hz,heq⟩ := mem_convexHull_iff_exists_fintype.mp hx'
  choose Y hY hY' using hz
  refine ⟨ι,hι,Y,w,hY,hw,hs,fun j => ?_⟩
  have h := hx j
  rw [← heq,Finset.sum_apply] at h
  simpa only [mix,hY',Pi.smul_apply,smul_eq_mul] using h.le

end Barycenter

section Exponential

variable {n k : ℕ} {ι : Type} [Fintype ι]

def val (X : Points n) (Y : ι → Points n) (w : ι → ℝ)
    (t v δ ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  (v+δ)*f 1 + ε*f (-2) + (∑ i,w i * Energy (dot f) (Y i))
    - Energy (dot f) X - (δ+ε)*f t

def lift (V : (ℝ → ℝ) → ℝ) (φ : ℝ → ℝ) (x : ℝ) :=
  V (fun y => φ y * expPot y x)

def Eval (V : (ℝ → ℝ) → ℝ) : Prop :=
  (∀ f g : ℝ → ℝ, ∀ a : ℝ, V (fun y => f y - a*g y) = V f - a*V g) ∧
  (∀ f : ℝ → ℝ → ℝ, ∀ g : ℝ → ℝ, ∀ x : ℝ, (∀ y, HasDerivAt (fun s => f s y) (g y) x) →
    HasDerivAt (fun s => V (f s)) (V g) x)

lemma eval_val (X : Points n) (Y : ι → Points n) (w : ι → ℝ) (t v δ ε : ℝ) :
    Eval (val X Y w t v δ ε) := by
  constructor
  · intro f g a
    have he (Z : Points n) : Energy (dot (fun y => f y - a*g y)) Z =
        Energy (dot f) Z - a*Energy (dot g) Z := by
      simp only [Energy,dot,Finset.sum_sub_distrib,Finset.mul_sum]
    have hs : ∑ i,w i * Energy (dot (fun y => f y - a*g y)) (Y i) =
        (∑ i,w i * Energy (dot f) (Y i)) - a*∑ i,w i * Energy (dot g) (Y i) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [he];ring
    unfold val
    rw [hs,he]
    ring
  · intro f g x hf
    have he (Z : Points n) : HasDerivAt (fun s => Energy (dot (f s)) Z) (Energy (dot g) Z) x := by
      unfold Energy dot
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j _
      exact hf _
    have hs : HasDerivAt (fun s => ∑ i,w i * Energy (dot (f s)) (Y i))
        (∑ i,w i * Energy (dot g) (Y i)) x :=
      HasDerivAt.fun_sum (fun i _ => (he (Y i)).const_mul (w i))
    exact (((((hf 1).const_mul (v+δ)).fun_add ((hf (-2)).const_mul ε)).fun_add hs).fun_sub
      (he X)).fun_sub ((hf t).const_mul (δ+ε))

variable {V : (ℝ → ℝ) → ℝ}

lemma Eval.der (h : Eval V) (φ : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (lift V φ) (lift V (fun y => φ y*y) x) x := by
  apply h.2 (fun s y => φ y * expPot y s) (fun y => φ y*y*expPot y x) x
  intro y
  have hh := ((hasDerivAt_id' x).const_mul y).exp.const_mul (φ y)
  simpa only [expPot,mul_one,mul_assoc,mul_comm y (Real.exp _)] using hh

lemma Eval.smooth (h : Eval V) (φ : ℝ → ℝ) (k : ℕ) :
    Differentiable ℝ (iteratedDeriv k (lift V φ)) := by
  induction k generalizing φ with
  | zero => rw [iteratedDeriv_zero];exact fun x => (h.der φ x).differentiableAt
  | succ k ih =>
    rw [iteratedDeriv_succ',show deriv (lift V φ) = lift V (fun y => φ y*y) from
      funext fun x => (h.der φ x).deriv]
    exact ih _

def P (l : List ℝ) (x : ℝ) := (l.map fun z => x-z).prod
def repeated (a : Fin k → ℝ) := List.ofFn a ++ List.ofFn a

lemma repeated_length (a : Fin k → ℝ) : (repeated a).length = 2*k := by
  simp [repeated,two_mul]

lemma repeated_zero (a : Fin k → ℝ) (y : ℝ) :
    P (repeated a) y = 0 ↔ y ∈ range a := by
  simp [P,repeated,List.prod_eq_zero_iff,List.mem_ofFn,sub_eq_zero,eq_comm]

lemma repeated_nn (a : Fin k → ℝ) (y : ℝ) : 0 ≤ P (repeated a) y := by
  simp only [P,repeated,List.map_append,List.prod_append]
  exact mul_self_nonneg _

lemma Eval.factors (h : Eval V) (φ : ℝ → ℝ) (l : List ℝ) :
    diffFactors l (lift V φ) = lift V (fun y => φ y*P l y) := by
  induction l generalizing φ with
  | nil => simp [diffFactors,P]
  | cons a l ih =>
    have e : (fun x => deriv (lift V φ) x - a*lift V φ x) = lift V (fun y => φ y*(y-a)) := by
      funext x
      rw [(h.der _ _).deriv]
      unfold lift
      rw [← h.1]
      exact congrArg V (funext fun y => by ring)
    rw [diffFactors,e,ih]
    simp [P,mul_assoc]

end Exponential

variable {n s m : ℕ} {X : Points n} {K : Set (Points n)} {v t ε δ : ℝ}
  {ι ν : Type} [Fintype ι] [Fintype ν]

lemma enumeration (X : Points n) :
    ∃ t : Fin (InnerValues X).ncard → ℝ, Function.Injective t ∧ range t = InnerValues X := by
  have hf : (InnerValues X).Finite := by
    refine (Set.finite_range fun a : Fin n × Fin n => ⟪X a.1,X a.2⟫).subset ?_
    rintro x ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  let e : Fin (InnerValues X).ncard ≃ ↥hf.toFinset :=
    Fintype.equivOfCardEq (by simp [ncard_eq_toFinset_card _ hf])
  refine ⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h),?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact hf.mem_toFinset.mp (e i).property
  · intro hx
    let y : ↥hf.toFinset := ⟨x,hf.mem_toFinset.mpr hx⟩
    exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩

def lo (t x : ℝ) := expPot t x - expPot (-2) x
def up (t x : ℝ) := Real.exp x - expPot t x
def target (t v ε x : ℝ) := v*Real.exp x - ε*lo t x

lemma inside (hx : Configuration X) (ht : t ∈ InnerValues X) : -2 < t ∧ t < 1 := by
  obtain ⟨i,j,hij,rfl⟩ := ht
  have hn := sq_nonneg ‖X i+X j‖
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne hij.ne)))
  rw [norm_add_sq_real,hx.2 i,hx.2 j] at hn
  rw [norm_sub_sq_real,hx.2 i,hx.2 j] at hp
  constructor <;> linarith

lemma lo_pos (ht : -2 < t) {x : ℝ} (hx : 0 < x) : 0 < lo t x :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right ht hx))

lemma up_pos (ht : t < 1) {x : ℝ} (hx : 0 < x) : 0 < up t x :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by simpa using mul_lt_mul_of_pos_right ht hx))

lemma slack (Y : ι → Points n) {w : ι → ℝ} (hs : ∑ i,w i = 1) (t v δ ε x : ℝ) :
    lift (val X Y w t v δ ε) (fun _ => 1) x =
      target t v ε x + δ * up t x - ∑ i,w i * gap X (Y i) x := by
  have e (y : ℝ) : 1 * expPot y x = expPot x y := by simp [expPot,mul_comm]
  have one : expPot x 1 = Real.exp x := by simp [expPot]
  have et (y : ℝ) : expPot x y = expPot y x := by unfold expPot;rw [mul_comm]
  simp only [lift,val,e,one,gap,target,lo,up,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,hs,et t,et (-2)]
  ring


-- In the finite-grid compression the game value has no sign restriction.
-- Include the normalization atom twice to remove its coefficient.
def both (a : Fin s → ℝ) := 1 :: 1 :: repeated a

lemma both_length (a : Fin s → ℝ) : (both a).length = 2*s+2 := by
  simp [both,repeated_length]

lemma Pboth (a : Fin s → ℝ) (y : ℝ) : P (both a) y = (y-1)^2 * P (repeated a) y := by
  simp [P,both,pow_two,mul_assoc]

lemma strict (hx : Configuration X) {a : Fin s → ℝ} (ha : range a = InnerValues X)
    (ht : t ∈ InnerValues X) (hε : 0 < ε)
    (Y : ι → Points n) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ℝ) :
    0 < diffFactors (both a) (lift (val X Y w t v δ ε) (fun _ => 1)) x := by
  let g := fun y => P (both a) y * expPot y x
  have hp (y : ℝ) : 0 ≤ g y := by
    unfold g;rw [Pboth]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (repeated_nn _ _)) (Real.exp_pos _).le
  have hp' : 0 < g (-2) := by
    apply mul_pos _ (Real.exp_pos _)
    rw [Pboth]
    apply mul_pos (by norm_num : (0:ℝ) < (-2-1)^2)
    apply lt_of_le_of_ne (repeated_nn _ _)
    intro he
    have hm := (repeated_zero a _).mp he.symm
    rw [ha] at hm
    exact lt_irrefl _ (inside hx hm).1
  have hm (y : ℝ) (hy : y ∈ InnerValues X) : g y = 0 := by
    rw [← ha] at hy
    unfold g
    rw [Pboth,(repeated_zero a y).mpr hy,mul_zero,zero_mul]
  have h0 : Energy (dot g) X = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    exact hm _ ⟨i,j,(Finset.mem_filter.mp hj).2,rfl⟩
  have hnn (i : ι) : 0 ≤ w i * Energy (dot g) (Y i) :=
    mul_nonneg (hw _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hp _)
  rw [(eval_val X Y w t v δ ε).factors]
  simp only [lift,one_mul]
  change 0 < val X Y w t v δ ε g
  have h1 : g 1 = 0 := by simp [g,Pboth]
  rw [val,h0,hm t ht,h1,mul_zero,mul_zero,sub_zero,sub_zero,zero_add]
  exact add_pos_of_pos_of_nonneg (mul_pos hε hp')
    (Finset.sum_nonneg fun i _ => hnn i)

lemma root_count {f : ℝ → ℝ} {b : ℕ} (hz : ZeroBound f univ b)
    (x : ν → ℝ) (hx : Function.Injective x) (he : ∀ j,f (x j) = 0) :
    Fintype.card ν ≤ b := by
  let e := Fintype.equivFin ν
  have h := hz _ (x ∘ e.symm) (fun _ => 1) (hx.comp e.symm.injective) (by
    intro i
    refine ⟨mem_univ _,Nat.one_pos,fun j hj => ?_⟩
    rw [show j = 0 by omega,iteratedDeriv_zero]
    exact he _)
  simpa using h

lemma tight (hM205 : M205) (hx : Configuration X) {a : Fin s → ℝ}
    (ha : range a = InnerValues X) (ht : t ∈ InnerValues X)
    (hε : 0 < ε) (Y : ι → Points n) {w : ι → ℝ}
    (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i = 1) (x : ν → ℝ)
    (hi : Function.Injective x)
    (he : ∀ j,(∑ i,w i*gap X (Y i) (x j)) = target t v ε (x j) + δ * up t (x j)) :
    Fintype.card ν ≤ 2*s+2 := by
  let V := val X Y w t v δ ε
  let f := lift V (fun _ => 1)
  have hz : ZeroBound f univ (2*s+2) := by
    rw [← both_length a]
    exact ((hM205 _ _).1 ((eval_val _ _ _ _ _ _ _).smooth _)
      (strict (δ := δ) (v := v) hx ha ht hε Y hw)).1
  have hf (j : ν) : f (x j) = 0 := by
    unfold f V
    rw [slack Y hs,he j,sub_self]
  exact root_count hz x hi hf

variable {a b : ℝ}

lemma on_grid (hM205 : M205) (hX : Configuration X) (hK : CompactRivals K)
    (hgame : Game X K (Icc a b) v) (ha : 0 < a)
    (ht : t ∈ InnerValues X) (hε : 0 < ε)
    (T : Finset ℝ) (hT : T.Nonempty) (hi : ∀ x ∈ T,x ∈ Icc a b) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Points n) (p : ι → ℝ),
      (∀ i,Y i ∈ K) ∧ (∀ i,0 ≤ p i) ∧ (∑ i,p i) = 1 ∧
      (active p).card ≤ 2*(InnerValues X).ncard+2 ∧
      ∀ x ∈ T,target t v ε x ≤ ∑ i,p i * gap X (Y i) x := by
  classical
  let _ : MeasurableSpace (Points n) := borel (Points n)
  let _ : BorelSpace (Points n) := ⟨rfl⟩
  have : Nonempty ↥T := hT.to_subtype
  have pos (j : ↥T) : 0 < j.val := ha.trans_le (hi _ j.property).1
  obtain ⟨π,hπ,hg⟩ := hgame.2
  let f (Y : Points n) (j : ↥T) := gap X Y j
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    unfold f gap Energy dot expPot
    fun_prop
  let r : ↥T → ℝ := fun j => target t v ε j
  let c : ↥T → ℝ := fun j => up t j
  have he (j : ↥T) : r j < ∫ Y,f Y j ∂π := by
    have h := hg _ (hi _ j.property)
    rw [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _),mul_comm] at h
    exact (sub_lt_self _ (mul_pos hε (lo_pos (inside hX ht).1 (pos j)))).trans_le h
  obtain ⟨ι,hι,Y,w,hY,hw,hm,hw'⟩ := approx_finite hK.1 hπ f hf r he
  let B (i : ι) := f (Y i)
  obtain ⟨p,δ,hp,hp',hδ,hg',hsize⟩ :=
    grid B r c (fun j => up_pos (inside hX ht).2 (pos j)) w hw hm hw'
  let S := Finset.univ.filter (fun j => mix B p j = r j + δ*c j)
  obtain ⟨u,_,hu⟩ := enumeration X
  have hs : Fintype.card ↥S ≤ 2*(InnerValues X).ncard+2 :=
    tight hM205 hX hu ht hε Y hp hp' (fun j : ↥S => j.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h))
      (fun j => (Finset.mem_filter.mp j.property).2)
  rw [Fintype.card_coe] at hs
  refine ⟨ι,hι,Y,p,hY,hp,hp',hsize.trans hs,fun x hx => ?_⟩
  let j : ↥T := ⟨x,hx⟩
  exact (le_add_of_nonneg_right (mul_nonneg hδ
    (up_pos (inside hX ht).2 (pos j)).le)).trans (hg' j)

def box (K : Set (Points n)) (m : ℕ) : Set ((Fin m → Points n) × (Fin m → ℝ)) :=
  {Y | ∀ i,Y i ∈ K} ×ˢ {p | (∀ i,0 ≤ p i) ∧ ∑ i,p i = 1}

lemma compact_box (hK : IsCompact K) : IsCompact (box K m) :=
  (isCompact_pi_infinite fun _ => hK).prod (by
    have hc : IsCompact {p : Fin m → ℝ | ∀ i,p i ∈ Icc (0:ℝ) 1} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    have hd := hc.inter_right (isClosed_eq
      (show Continuous (fun p : Fin m → ℝ => ∑ i,p i) by fun_prop) (continuous_const (y := (1:ℝ))))
    convert hd using 1
    ext p
    exact ⟨fun h => ⟨fun i => ⟨h.1 i,(Finset.single_le_sum
      (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq h.2⟩,h.2⟩,
      fun h => ⟨fun i => (h.1 i).1,h.2⟩⟩)

lemma sum_active (Y : ι → Points n) {p : ι → ℝ} (hp : ∀ i,0 ≤ p i)
    (f : Points n → ℝ) :
    (∑ i : ↥(active p), p i * f (Y i)) = ∑ i,p i * f (Y i) := by
  rw [Finset.sum_coe_sort (active p) (fun i => p i * f (Y i))]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have h : p i = 0 := le_antisymm (not_lt.mp (mt mem_act.mpr hi)) (hp i)
  rw [h,zero_mul]

lemma pad (hK : K.Nonempty) {Y : ι → Points n} {p : ι → ℝ}
    (hY : ∀ i,Y i ∈ K) (hp : ∀ i,0 ≤ p i) (hs : ∑ i,p i = 1)
    (hm : (active p).card ≤ m) :
    ∃ z ∈ box K m,∀ f : Points n → ℝ,(∑ j,z.2 j * f (z.1 j)) = ∑ i,p i * f (Y i) := by
  classical
  obtain ⟨y,hy⟩ := hK
  let S := active p
  obtain ⟨e⟩ : Nonempty (↥S ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [S] using hm)
  let Z : Fin m → Points n := Function.extend e (fun i => Y i) (fun _ => y)
  let q : Fin m → ℝ := Function.extend e (fun i => p i) (fun _ => 0)
  have q0 (j : Fin m) (hj : j ∉ range e) : q j = 0 := Function.extend_apply' _ _ _ hj
  have ok (j : Fin m) : Z j ∈ K ∧ 0 ≤ q j := by
    by_cases h : j ∈ range e
    · obtain ⟨i,rfl⟩ := h
      simp only [Z,q,e.injective.extend_apply]
      exact ⟨hY _,hp _⟩
    · rw [q0 _ h,show Z j = y from Function.extend_apply' _ _ _ h]
      exact ⟨hy,le_rfl⟩
  have eq (f : Points n → ℝ) : (∑ j,q j * f (Z j)) = ∑ i,p i * f (Y i) := by
    rw [← sum_active Y hp]
    symm
    exact Fintype.sum_of_injective e e.injective _ _ (fun j hj => by rw [q0 j hj,zero_mul])
      (fun i => by simp only [Z,q,e.injective.extend_apply])
  exact ⟨(Z,q),⟨fun j => (ok j).1,fun j => (ok j).2,by simpa [hs] using eq (fun _ => 1)⟩,eq⟩

lemma trim {z : (Fin m → Points n) × (Fin m → ℝ)} (hz : z ∈ box K m)
    (he : ∀ x ∈ Icc a b, v * Real.exp x ≤ ∑ i,z.2 i * gap X (z.1 i) x) :
    RivalAverage X K (Icc a b) m v := by
  let S := active z.2
  let e : Fin S.card ≃ ↥S := Fintype.equivOfCardEq (by simp)
  have eq (f : Points n → ℝ) :
      (∑ i,z.2 (e i) * f (z.1 (e i))) = ∑ i,z.2 i * f (z.1 i) := by
    rw [← sum_active z.1 hz.2.1]
    exact e.sum_comp (fun j : ↥S => z.2 j * f (z.1 j))
  refine ⟨S.card,fun i => z.1 (e i),fun i => z.2 (e i),
    by simpa using Finset.card_le_univ S,
    fun i => ⟨mem_act.mp (e i).property,hz.1 _⟩,?_,fun x hx => ?_⟩
  · simpa [hz.2.2] using eq (fun _ => 1)
  · rw [eq (fun Z => gap X Z x)]
    exact he x hx

lemma compress (hM205 : M205) (hn : 2 ≤ n) (hX : Configuration X)
    (hK : CompactRivals K) (ha : 0 < a) (hab : a < b)
    (hgame : Game X K (Icc a b) v) :
    RivalAverage X K (Icc a b) (2*(InnerValues X).ncard+2) v := by
  classical
  obtain ⟨t,ht⟩ : (InnerValues X).Nonempty :=
    ⟨_,⟨0,by omega⟩,⟨1,by omega⟩,show 0 < (1:ℕ) from Nat.one_pos,rfl⟩
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < lo t x :=
    lo_pos (inside hX ht).1 (ha.trans_le hx.1)
  let m := 2*(InnerValues X).ncard+2
  let U := ↥(Icc a b) × ↥(Ioi (0 : ℝ))
  let C (u : U) := {z : (Fin m → Points n) × (Fin m → ℝ) |
    target t v u.2 u.1 ≤ ∑ j,z.2 j * gap X (z.1 j) u.1}
  have hc (u : U) : IsClosed (C u) := by
    apply isClosed_le continuous_const
    unfold gap Energy dot expPot
    fun_prop
  have hf (u : Finset U) : (box K m ∩ ⋂ i ∈ u,C i).Nonempty := by
    let T := insert a (u.image (fun i => i.1.val))
    have hi (x : ℝ) (hx : x ∈ T) : x ∈ Icc a b := by
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact left_mem_Icc.mpr hab.le
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact i.1.property
    let A := insert 1 (u.image (fun i => i.2.val))
    have hnA : A.Nonempty := Finset.insert_nonempty _ _
    let ε := A.min' hnA
    have hε : 0 < ε := by
      rcases Finset.mem_insert.mp (A.min'_mem hnA) with h|h
      · exact lt_of_lt_of_eq zero_lt_one h.symm
      obtain ⟨i,_,h'⟩ := Finset.mem_image.mp h
      exact lt_of_lt_of_eq i.2.property h'
    obtain ⟨ι,hι,Y,p,hY,hp',hs,hm,he⟩ := on_grid hM205 hX hK hgame ha ht hε
      T (Finset.insert_nonempty _ _) hi
    obtain ⟨z,hz,he'⟩ := pad hK.2.1 hY hp' hs hm
    refine ⟨z,hz,mem_iInter₂.mpr fun i hi => ?_⟩
    change target _ _ _ _ ≤ ∑ j,z.2 j * gap X (z.1 j) i.1
    rw [he' (fun Z => gap X Z i.1)]
    have hmin : ε ≤ i.2.val := A.min'_le _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hmin
      (hp i.1 i.1.property).le) _).trans
      (he i.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)))
  obtain ⟨z,hz,he⟩ := (compact_box hK.1).inter_iInter_nonempty C hc hf
  refine trim hz (fun x hx => ?_)
  by_contra! h
  let d := v * Real.exp x - ∑ i,z.2 i * gap X (z.1 i) x
  let ε := d / (2*lo t x)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (mul_pos zero_lt_two (hp x hx))
  have h' := mem_iInter.mp he (⟨⟨x,hx⟩,⟨ε,hε⟩⟩ : U)
  change v * Real.exp x - ε * lo t x ≤ ∑ i,z.2 i * gap X (z.1 i) x at h'
  have hh : ε * (2*lo t x) = d := div_mul_cancel₀ _
    (mul_pos zero_lt_two (hp x hx)).ne'
  unfold d at hh
  linarith



section Error

variable {k : ℕ} (X : Points n) (Y : Fin k → Points n) (w : Fin k → ℝ)

def error (v x : ℝ) := (∑ i, w i * gap X (Y i) x) - v * Real.exp x

lemma error_zero (v : ℝ) : error X Y w v 0 = -v := by
  simp [error,gap,Energy,dot,expPot]

lemma error_continuous (v : ℝ) : Continuous (error X Y w v) := by
  unfold error gap Energy dot expPot
  fun_prop

lemma Eval.neg {V : (ℝ → ℝ) → ℝ} (h : Eval V) : Eval (fun f => -V f) := by
  constructor
  · intro f g a
    change -V (fun y => f y-a*g y) = -V f-a*(-V g)
    rw [h.1]
    ring
  · intro f g x hf
    exact (h.2 f g x hf).neg

def pert (v ε : ℝ) (f : ℝ → ℝ) := -val X Y w 1 (v+ε) 0 ε f

lemma repr (hw : ∑ i,w i = 1) (v ε : ℝ) (x : ℝ) :
    lift (pert X Y w v ε) (fun _ => 1) x = error X Y w v x - ε*expPot (-2) x := by
  change -lift (val X Y w 1 (v+ε) 0 ε) (fun _ => 1) x = _
  rw [slack Y hw]
  simp only [error,target,lo,up,expPot,one_mul]
  ring

lemma pert_pos (hX : Configuration X) (hY : ∀ i,UnitPoints (Y i))
    (hw : ∀ i, 0 ≤ w i) {u : Fin s → ℝ} (hu : range u = InnerValues X)
    (v : ℝ) (hε : 0 < ε) (x : ℝ) :
    0 < diffFactors (1 :: repeated u) (lift (pert X Y w v ε) (fun _ => 1)) x := by
  let g := fun t => P (1 :: repeated u) t * expPot t x
  have gp (t : ℝ) : g t = (t-1)*P (repeated u) t * expPot t x := by simp [g,P]
  have ng (t : ℝ) (ht : t ≤ 1) : g t ≤ 0 := by
    rw [gp]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (repeated_nn _ _))
      (Real.exp_pos _).le
  have neg : g (-2) < 0 := by
    have pos : 0 < P (repeated u) (-2) := by
      refine (repeated_nn _ _).lt_of_ne ?_
      intro e
      have h := (repeated_zero u _).mp e.symm
      rw [hu] at h
      exact lt_irrefl _ (inside hX h).1
    rw [gp]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) pos) (Real.exp_pos _)
  have h0 : Energy (dot g) X = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have eq : ⟪X i,X j⟫ ∈ range u := hu.symm ▸
      (show ⟪X i,X j⟫ ∈ InnerValues X from ⟨i,j,(Finset.mem_filter.mp hj).2,rfl⟩)
    unfold dot
    rw [gp,(repeated_zero u _).mpr eq,mul_zero,zero_mul]
  have nn : (∑ i,w i*Energy (dot g) (Y i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
      (Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun l _ => ng _ ?_)
    have q := sq_nonneg ‖Y i j - Y i l‖
    rw [norm_sub_sq_real,hY i j,hY i l] at q
    linarith
  have ev : Eval (pert X Y w v ε) := (eval_val _ _ _ _ _ _ _).neg
  rw [ev.factors]
  simp only [lift,one_mul]
  change 0 < pert X Y w v ε g
  have g1 : g 1 = 0 := by simp [gp]
  rw [pert,val,h0,g1]
  linarith [mul_neg_of_pos_of_neg hε neg]

end Error


section Separators

variable {k : ℕ}

lemma analytic_error (X : Points n) (Y : Fin k → Points n) (w : Fin k → ℝ) (v : ℝ) :
    AnalyticOnNhd ℝ (error X Y w v) univ := by
  intro x _
  have h (Z : Points n) : AnalyticAt ℝ (fun t => Energy (dot (expPot t)) Z) x := by
    unfold Energy dot expPot
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact (analyticAt_id.mul (analyticAt_const (v := ⟪Z i,Z j⟫))).rexp
  have g : AnalyticAt ℝ (fun t => ∑ i,w i*gap X (Y i) t) x := by
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (analyticAt_const (v := w i)).mul ((h X).sub (h (Y i)))
  exact g.sub ((analyticAt_const (v := v)).mul analyticAt_id.rexp)

lemma positive_between {F : ℝ → ℝ} (an : AnalyticOnNhd ℝ F univ) (z : 0 < F 0)
    {x y : ℝ} (xy : x < y) (nn : ∀ t ∈ Ioo x y,0 ≤ F t) :
    ∃ t ∈ Ioo x y,0 < F t := by
  by_contra! bad
  obtain ⟨u,ux,uy⟩ := exists_between xy
  have vanish : F =ᶠ[𝓝 u] 0 := by
    filter_upwards [Ioo_mem_nhds ux uy] with t ht
    exact (bad _ ht).antisymm (nn _ ht)
  have h := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero an
    isPreconnected_univ (mem_univ u) vanish
  exact z.ne' (h (mem_univ 0))

end Separators


section Count

def shifted (F : ℝ → ℝ) (e x : ℝ) := F x - e * expPot (-2) x

/-- Only simple, separated roots are needed. At the selected zeros the
small exponential perturbation makes the function negative. Each positive
separator contributes the two roots on its flanks. -/
lemma count (F : ℝ → ℝ) (hf : Continuous F) (h0 : 0 < F 0)
    (S : Finset ℝ) (hne : S.Nonempty) (hs : ∀ x ∈ S, 0 < x ∧ F x = 0)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ t ∈ Ioo x y, 0 < F t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ m ∈ S, ∃ Z : Finset ℝ,
      Z.card = 2*S.card-1 ∧ ∀ z ∈ Z, z < m ∧ shifted F e z = 0 := by
  classical
  have pos (x : ℝ) (h : 0 < F x) : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < shifted F e x := by
    have c : Continuous (fun e => shifted F e x) := by unfold shifted;fun_prop
    exact c.continuousWithinAt.eventually (lt_mem_nhds (by simpa [shifted] using h :
      0 < shifted F 0 x))
  have neg (x : ℝ) (h : F x = 0) (e : ℝ) (he : 0 < e) : shifted F e x < 0 := by
    unfold shifted
    rw [h]
    exact sub_neg.mpr (mul_pos he (Real.exp_pos _))
  have co (e : ℝ) : Continuous (shifted F e) := by unfold shifted expPot;fun_prop
  induction S using Finset.induction_on_max with
  | empty => simp at hne
  | insert m S lt ih =>
    have hm := hs m (Finset.mem_insert_self _ _)
    have nn : m ∉ S := fun h => lt_irrefl _ (lt m h)
    by_cases ne : S.Nonempty
    · have sub := Finset.subset_insert m S
      have ih' := ih ne (fun x hx => hs x (sub hx))
        (fun x hx y hy => sep x (sub hx) y (sub hy))
      have all : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x ∈ S,
          ∃ t ∈ Ioo x m, 0 < shifted F e t := by
        refine (eventually_all_finset S).2 ?_
        intro x hx
        obtain ⟨t,ht,h⟩ := sep x (sub hx) m (Finset.mem_insert_self _ _) (lt x hx)
        exact (pos t h).mono fun e he => ⟨t,ht,he⟩
      filter_upwards [ih',all,self_mem_nhdsWithin] with e ie ae he
      obtain ⟨x,hx,Z,zs,hz⟩ := ie
      obtain ⟨t,ht,pt⟩ := ae x hx
      obtain ⟨l,hl,fl⟩ := intermediate_value_Ioo ht.1.le (co e).continuousOn
        (show (0:ℝ) ∈ Ioo (shifted F e x) (shifted F e t) from
          ⟨neg x (hs x (sub hx)).2 e he,pt⟩)
      obtain ⟨r,hr,fr⟩ := intermediate_value_Ioo' ht.2.le (co e).continuousOn
        (show (0:ℝ) ∈ Ioo (shifted F e m) (shifted F e t) from ⟨neg m hm.2 e he,pt⟩)
      have ln : l ∉ Z := fun h => (hz l h).1.not_ge hl.1.le
      have rn : r ∉ insert l Z := by
        intro h
        rcases Finset.mem_insert.mp h with h|h
        · exact (hl.2.trans hr.1).ne' h
        · exact (hz r h).1.not_ge ((ht.1.trans hr.1).le)
      refine ⟨m,Finset.mem_insert_self _ _,insert r (insert l Z),?_,?_⟩
      · rw [Finset.card_insert_of_notMem rn,Finset.card_insert_of_notMem ln,
          Finset.card_insert_of_notMem nn]
        have num := Finset.card_pos.mpr ne
        omega
      · intro z h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact ⟨hr.2,fr⟩
        rcases Finset.mem_insert.mp h with rfl|h
        · exact ⟨hl.2.trans ht.2,fl⟩
        exact ⟨(hz z h).1.trans (lt x hx),(hz z h).2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      filter_upwards [pos 0 h0,self_mem_nhdsWithin] with e h he
      obtain ⟨x,hx,fx⟩ := intermediate_value_Ioo' hm.1.le (co e).continuousOn
        (show (0:ℝ) ∈ Ioo (shifted F e m) (shifted F e 0) from ⟨neg m hm.2 e he,h⟩)
      exact ⟨m,by simp,{x},by simp,by simpa using And.intro hx.2 fx⟩

end Count


section Nodes

lemma before_negative {F : ℝ → ℝ} {m : ℝ} {d : ℕ} (hd : 0 < d)
    (sign : ∀ b : ℝ, 0 < d → ¬ ZeroBound F (Iic b) (d-1) → ∀ t, b < t → 0 < F t)
    (neg : F m < 0) {Z : Finset ℝ} (hz : ∀ z ∈ Z, z < m ∧ F z = 0) : Z.card < d := by
  classical
  by_cases h : Z.Nonempty
  · let b := Z.max' h
    have zb : ZeroBound F (Iic b) (d-1) := by
      by_contra e
      exact neg.not_ge (sign _ hd e _ (hz _ (Z.max'_mem h)).1).le
    let u : Fin Z.card ≃ ↥Z := Fintype.equivOfCardEq (by simp)
    have t := zb _ (fun i => (u i).val) (fun _ => 1)
      (fun _ _ e => u.injective (Subtype.ext e)) (by
        intro i
        exact ⟨Finset.le_max' _ _ (u i).property,Nat.one_pos,fun j hj => by
          rw [show j = 0 by omega,iteratedDeriv_zero];exact (hz _ (u i).property).2⟩)
    simp at t
    omega
  · simpa only [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty] using hd

lemma count_error (hM205 : M205) {k : ℕ} {Y : Fin k → Points n} {w : Fin k → ℝ}
    (hX : Configuration X) (hY : ∀ i,UnitPoints (Y i)) (hw : ∀ i,0 ≤ w i)
    (hs : ∑ i,w i = 1) (ha : 0 < a) (hv : v < 0)
    (nn : ∀ t ∈ Icc a b, 0 ≤ error X Y w v t)
    (S : Finset ℝ) (hz : ∀ x ∈ S,x ∈ Icc a b ∧ error X Y w v x = 0) :
    S.card ≤ (InnerValues X).ncard := by
  classical
  by_cases ne : S.Nonempty
  · let F := error X Y w v
    have h0 : 0 < F 0 := by unfold F;rw [error_zero];linarith
    have sep (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) (xy : x < y) :
        ∃ t ∈ Ioo x y,0 < F t :=
      positive_between (analytic_error _ _ _ _) h0 xy fun t ht =>
        nn _ ⟨(hz _ hx).1.1.trans ht.1.le,ht.2.le.trans (hz _ hy).1.2⟩
    have hh := count F (error_continuous _ _ _ _) h0 S ne
      (fun x hx => ⟨ha.trans_le (hz _ hx).1.1,(hz _ hx).2⟩) sep
    obtain ⟨e,he,m,hm,Z,card,Zh⟩ := ((eventually_mem_nhdsWithin (a := 0)
      (s := Ioi (0:ℝ))).and hh).exists
    change 0 < e at he
    obtain ⟨u,_,hu⟩ := enumeration X
    have ev : Eval (pert X Y w v e) := (eval_val _ _ _ _ _ _ _).neg
    have sig := ((hM205 (1 :: repeated u) _).1 (ev.smooth _)
      (pert_pos X Y w hX hY hw hu v he)).2
    have eq : lift (pert X Y w v e) (fun _ => 1) = shifted F e :=
      funext fun x => repr X Y w hs v e x
    rw [eq,List.length_cons,repeated_length] at sig
    have neg : shifted F e m < 0 := by
      unfold shifted F
      rw [(hz _ hm).2]
      exact sub_neg.mpr (mul_pos he (Real.exp_pos _))
    have q := before_negative (by omega) sig neg Zh
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

lemma error_nodes (hM205 : M205) {k : ℕ} {Y : Fin k → Points n} {w : Fin k → ℝ}
    (hX : Configuration X) (hY : ∀ i,UnitPoints (Y i)) (hw : ∀ i,0 ≤ w i)
    (hs : ∑ i,w i = 1) (ha : 0 < a) (hv : v < 0)
    (nn : ∀ t ∈ Icc a b, 0 ≤ error X Y w v t) :
    ∃ S : Finset ℝ, S.card ≤ (InnerValues X).ncard ∧
      ∀ x, x ∈ S ↔ x ∈ Icc a b ∧ error X Y w v x = 0 := by
  let Z := {x | x ∈ Icc a b ∧ error X Y w v x = 0}
  have bound (S : Finset ℝ) (h : (S : Set ℝ) ⊆ Z) := count_error hM205 hX hY hw hs ha hv nn S
    (fun _ hx => h hx)
  have fin : Z.Finite := by
    by_contra h
    obtain ⟨s,hz,cs⟩ := Set.Infinite.exists_subset_card_eq h ((InnerValues X).ncard+1)
    have c := bound s hz
    omega
  exact ⟨fin.toFinset,bound _ (by simp),fun _ => fin.mem_toFinset⟩

end Nodes


section Support

variable {σ : Measure ℝ}

lemma complementarity {k : ℕ} {Y : Fin k → Points n} {w : Fin k → ℝ}
    (hY : ∀ i,Y i ∈ K) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i = 1)
    (nn : ∀ t ∈ Icc a b,0 ≤ error X Y w v t) (hσ : ProbOn (Icc a b) σ)
    (win : ∀ Z ∈ K,(∫ x, Real.exp (-x)*gap X Z x ∂σ) ≤ v) :
    ∀ᵐ x ∂σ, x ∈ Icc a b ∧ error X Y w v x = 0 := by
  have prob : IsProbabilityMeasure σ := ⟨hσ.1⟩
  have ae : ∀ᵐ x ∂σ,x ∈ Icc a b := ae_iff.mpr hσ.2
  let f (i : Fin k) (x : ℝ) := w i * (Real.exp (-x)*gap X (Y i) x)
  have hi (i : Fin k) (_ : i ∈ Finset.univ) : Integrable (f i) σ := by
    have hc : Continuous (f i) := by unfold f gap Energy dot expPot;fun_prop
    have h := hc.continuousOn.integrableOn_compact (μ := σ)
      (isCompact_Icc (a := a) (b := b))
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem ae] at h
  let G := fun x => (∑ i,f i x) - v
  have gi : Integrable G σ := (integrable_finsetSum _ hi).sub (integrable_const v)
  have eq (x) : G x = Real.exp (-x) * error X Y w v x := by
    unfold G f error
    rw [mul_sub,Finset.mul_sum,← mul_assoc,mul_comm (Real.exp (-x)) v,mul_assoc,
      Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]
    exact congrArg (fun z => z-v)
      (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)
  have ge : 0 ≤ᵐ[σ] G := ae.mono fun x hx => by
    rw [eq]
    exact mul_nonneg (Real.exp_pos _).le (nn _ hx)
  have neg : (∫ x,G x ∂σ) ≤ 0 := by
    unfold G
    rw [integral_sub (integrable_finsetSum _ hi) (integrable_const _),integral_finsetSum _ hi,
      integral_const,probReal_univ,one_smul]
    apply sub_nonpos.mpr
    calc
      _ ≤ ∑ i,w i*v := by
        apply Finset.sum_le_sum
        intro i _
        unfold f
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (win _ (hY i)) (hw i)
      _ = v := by rw [← Finset.sum_mul,hs,one_mul]
  have h0 := (integral_eq_zero_iff_of_nonneg_ae ge gi).mp
    (neg.antisymm (integral_nonneg_of_ae ge))
  filter_upwards [ae,h0] with x hx h
  rw [eq] at h
  exact ⟨hx,(mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'⟩

lemma nodes {S : Finset ℝ} (hs : S.card ≤ m) (ae : ∀ᵐ x ∂σ, x ∈ S) :
    ¬ AtLeastNodes σ (m+1) := by
  rintro ⟨x,hx,h⟩
  have mem (i) : x i ∈ S := by
    by_contra bad
    have op : (↑S : Set ℝ)ᶜ ∈ 𝓝 (x i) := S.finite_toSet.isClosed.isOpen_compl.mem_nhds bad
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp op
    exact (h i).2 r hr (measure_mono_null sub (ae_iff.mp ae))
  have le := Fintype.card_le_of_injective (fun i => (⟨x i,mem i⟩ : ↥S))
    (fun i j e => hx (congrArg Subtype.val e))
  rw [Fintype.card_fin,Fintype.card_coe] at le
  omega

lemma integral_atoms [IsProbabilityMeasure σ] (S : Finset ℝ)
    (ae : ∀ᵐ x ∂σ, x ∈ S) (f : ℝ → ℝ) :
    (∫ x, f x ∂σ) = ∑ i ∈ S,σ.real {i} * f i := by
  classical
  let g := fun i : ℝ => ({i} : Set ℝ).indicator (fun _ => f i)
  have eq : f =ᵐ[σ] fun x => ∑ i ∈ S,g i x := by
    filter_upwards [ae] with x hx
    simp [g,hx]
  have hi (i : ℝ) (_ : i ∈ S) : Integrable (g i) σ :=
    (integrable_const _).indicator (measurableSet_singleton _)
  rw [integral_congr_ae eq,integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_const _ (measurableSet_singleton _)

lemma mix_energy {k : ℕ} (z p : Fin k → ℝ) (Y : Points n) :
    Energy (dot (mixture p z)) Y = ∑ i,p i*Energy (dot (expPot (z i))) Y := by
  unfold Energy dot mixture
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ∑ l ∈ Finset.univ.filter (fun l => j < l),
    p i * expPot (z i) ⟪Y j,Y l⟫)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma win_atoms {S : Finset ℝ} (hs : S.card ≤ m) (ae : ∀ᵐ x ∂σ, x ∈ S)
    (mem : ∀ x ∈ S, x ∈ Icc a b) (ha : 0 < a) (hv : v < 0)
    (hσ : ProbOn (Icc a b) σ)
    (win : ∀ Z ∈ K,(∫ x, Real.exp (-x)*gap X Z x ∂σ) ≤ v) :
    StrictWin X K (Icc a b) m := by
  classical
  have prob : IsProbabilityMeasure σ := ⟨hσ.1⟩
  let T := S.filter (fun x => 0 < σ.real {x})
  have sub : T ⊆ S := Finset.filter_subset _ _
  have tm (x) (h : x ∈ T) := mem x (sub h)
  let e : Fin T.card ≃ ↥T := Fintype.equivOfCardEq (by simp)
  let z := fun i => (e i).val
  let p := fun i => σ.real {z i} * Real.exp (-z i)
  have pos (i) : 0 < p i :=
    mul_pos (Finset.mem_filter.mp (e i).property).2 (Real.exp_pos _)
  have form (f : ℝ → ℝ) : (∫ x,f x ∂σ) = ∑ i,σ.real {z i}*f (z i) := by
    rw [integral_atoms S ae]
    have eq := e.sum_comp (fun i : ↥T => σ.real {i.val} * f i.val)
    rw [Finset.sum_coe_sort T (fun i => σ.real {i} * f i)] at eq
    refine Eq.trans (Finset.sum_subset sub ?_).symm eq.symm
    intro i hi hi'
    have q : σ.real {i} = 0 :=
      le_antisymm (not_lt.mp fun h => hi' (Finset.mem_filter.mpr ⟨hi,h⟩)) measureReal_nonneg
    rw [q,zero_mul]
  have pc : 0 < T.card := by
    by_contra! q
    have h := form (fun _ => 1)
    have : IsEmpty (Fin T.card) := ⟨fun i => Nat.not_lt_zero i.val (i.isLt.trans_le q)⟩
    simp at h
  refine ⟨T.card,p,z,⟨pc,fun i j h => e.injective (Subtype.ext h),
    fun i => ⟨pos i,ha.trans_le (tm _ (e i).property).1⟩⟩,
    (Finset.card_le_card sub).trans hs,fun i => tm _ (e i).property,?_⟩
  intro Z hz
  have lt := (win _ hz).trans_lt hv
  rw [form] at lt
  rw [mix_energy,mix_energy]
  apply sub_neg.mp
  rw [← Finset.sum_sub_distrib]
  exact lt_of_eq_of_lt (Finset.sum_congr rfl (fun i _ => by unfold gap p;ring)) lt

end Support

end M223Proof

open M223Proof

end

open M223Proof MeasureTheory Filter Set

theorem verifiedM223 (hM205 : M205) (hM206 : M206) (hM228 : M228) (hM221 : M221) : M223 := by
  intro n X K a b v hn hX hK ha hab game hv
  obtain ⟨k,Y,w,_,hp,hs,he⟩ := compress hM205 hn hX hK ha hab game
  have hw (i) := (hp i).1.le
  have hy (i) := (hp i).2
  have nn (x) (hx : x ∈ Icc a b) : 0 ≤ M223Proof.error X Y w v x := sub_nonneg.mpr (he x hx)
  obtain ⟨S,small,eq⟩ := error_nodes hM205 hX (fun i => hK.2.2 _ (hy i)) hw hs ha hv nn
  have all (σ : Measure ℝ) (hσ : ProbOn (Icc a b) σ)
      (win : ∀ Z ∈ K, (∫ x, Real.exp (-x) * gap X Z x ∂σ) ≤ v) :
      ∀ᵐ x ∂σ,x ∈ S :=
    (complementarity hy hw hs nn hσ win).mono fun x hx => (eq x).mpr hx
  refine ⟨?_,fun σ hσ win => nodes small (all σ hσ win)⟩
  obtain ⟨σ,hσ,win⟩ := game.1
  exact win_atoms small (all σ hσ win) (fun x hx => ((eq x).mp hx).1) ha hv hσ win

end Sphere.Proofs
