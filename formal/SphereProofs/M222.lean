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

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M222Aux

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

lemma vanish_at_zero (X : Points n) (Y : ι → Points n) {w : ι → ℝ}
    (hs : ∑ i,w i = 1) (t δ ε : ℝ) :
    lift (val X Y w t 0 δ ε) (fun _ => 1) 0 = 0 := by
  have he (Z : Points n) : gap X Z 0 = 0 := by simp [gap,Energy,dot,expPot]
  rw [slack Y hs]
  simp [target,lo,up,he,expPot]

-- The offset ε(e^(t x) - e^(-2x)) vanishes at 0 and is positive on
-- the test interval. Its -2 atom makes the annihilated error strictly
-- positive even for rivals with exactly the same edge distribution.
lemma strict (hx : Configuration X) {a : Fin s → ℝ} (ha : range a = InnerValues X)
    (ht : t ∈ InnerValues X) (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (Y : ι → Points n) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ℝ) :
    0 < diffFactors (repeated a) (lift (val X Y w t v δ ε) (fun _ => 1)) x := by
  let g := fun y => P (repeated a) y * expPot y x
  have hp (y : ℝ) : 0 ≤ g y := mul_nonneg (repeated_nn _ _) (Real.exp_pos _).le
  have hp' : 0 < g (-2) := by
    apply mul_pos _ (Real.exp_pos _)
    apply lt_of_le_of_ne (repeated_nn _ _)
    intro he
    have hm := (repeated_zero a _).mp he.symm
    rw [ha] at hm
    exact lt_irrefl _ (inside hx hm).1
  have hm (y : ℝ) (hy : y ∈ InnerValues X) : g y = 0 := by
    rw [← ha] at hy
    unfold g
    rw [(repeated_zero a y).mpr hy,zero_mul]
  have h0 : Energy (dot g) X = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    exact hm _ ⟨i,j,(Finset.mem_filter.mp hj).2,rfl⟩
  have hnn (i : ι) : 0 ≤ w i * Energy (dot g) (Y i) :=
    mul_nonneg (hw _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hp _)
  rw [(eval_val X Y w t v δ ε).factors]
  simp only [lift,one_mul]
  change 0 < val X Y w t v δ ε g
  rw [val,h0,hm t ht,mul_zero,sub_zero,sub_zero]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (mul_nonneg (add_nonneg hv hδ) (hp _)) (mul_pos hε hp'))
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

def budget (s : ℕ) (v : ℝ) := if v = 0 then 2*s-1 else 2*s

lemma tight (hM205 : M205) (hx : Configuration X) {a : Fin s → ℝ}
    (ha : range a = InnerValues X) (ht : t ∈ InnerValues X)
    (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hε : 0 < ε) (Y : ι → Points n) {w : ι → ℝ}
    (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i = 1) (x : ν → ℝ)
    (hi : Function.Injective x) (hp : ∀ j,0 < x j)
    (he : ∀ j,(∑ i,w i*gap X (Y i) (x j)) = target t v ε (x j) + δ * up t (x j)) :
    Fintype.card ν ≤ budget s v := by
  let V := val X Y w t v δ ε
  let f := lift V (fun _ => 1)
  have hz : ZeroBound f univ (2*s) := by
    rw [← repeated_length a]
    exact ((hM205 _ _).1 ((eval_val _ _ _ _ _ _ _).smooth _)
      (strict hx ha ht hv hδ hε Y hw)).1
  have hf (j : ν) : f (x j) = 0 := by
    unfold f V
    rw [slack Y hs,he j,sub_self]
  by_cases hv' : v = 0
  · have h0 : f 0 = 0 := by unfold f V;rw [hv'];exact vanish_at_zero _ _ hs _ _ _
    let z := fun i : Option ν => i.elim 0 x
    have hinj : Function.Injective z := by
      rintro (_|i) (_|j) h
      · rfl
      · exact ((hp j).ne h).elim
      · exact ((hp i).ne' h).elim
      · exact congrArg some (hi h)
    have h := root_count hz z hinj (by rintro (_|i);exact h0;exact hf i)
    rw [Fintype.card_option] at h
    rw [budget,ite_eq_left hv']
    omega
  · rw [budget,ite_eq_right hv']
    exact root_count hz x hi hf


variable {a b : ℝ}

lemma on_grid (hM205 : M205) (hX : Configuration X) (hK : CompactRivals K)
    (hv : 0 ≤ v) (hgame : Game X K (Icc a b) v) (ha : 0 < a)
    (ht : t ∈ InnerValues X) (hε : 0 < ε)
    (T : Finset ℝ) (hT : T.Nonempty) (hi : ∀ x ∈ T,x ∈ Icc a b) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Points n) (p : ι → ℝ),
      (∀ i,Y i ∈ K) ∧ (∀ i,0 ≤ p i) ∧ (∑ i,p i) = 1 ∧
      (active p).card ≤ budget (InnerValues X).ncard v ∧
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
  have hs : Fintype.card ↥S ≤ budget (InnerValues X).ncard v :=
    tight hM205 hX hu ht hv hδ hε Y hp hp' (fun j : ↥S => j.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun j => pos j)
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
    (hgame : Game X K (Icc a b) v) (hv : 0 ≤ v) :
    RivalAverage X K (Icc a b) (budget (InnerValues X).ncard v) v := by
  classical
  obtain ⟨t,ht⟩ : (InnerValues X).Nonempty :=
    ⟨_,⟨0,by omega⟩,⟨1,by omega⟩,show 0 < (1:ℕ) from Nat.one_pos,rfl⟩
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < lo t x :=
    lo_pos (inside hX ht).1 (ha.trans_le hx.1)
  let m := budget (InnerValues X).ncard v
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
    obtain ⟨ι,hι,Y,p,hY,hp',hs,hm,he⟩ := on_grid hM205 hX hK hv hgame ha ht hε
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

lemma reverse (hgame : Game X K (Icc a b) v) (hδ : 0 < δ)
    (hr : RivalAverage X K (Icc a b) m δ) : 0 < v := by
  obtain ⟨σ,hσ,hg⟩ := hgame.1
  obtain ⟨k,Y,p,_,hp,hs,he⟩ := hr
  have hprob : IsProbabilityMeasure σ := ⟨hσ.1⟩
  have hae : ∀ᵐ x ∂σ,x ∈ Icc a b := ae_iff.mpr hσ.2
  let f (i : Fin k) (x : ℝ) := p i * (Real.exp (-x) * gap X (Y i) x)
  have hi (i : Fin k) (_ : i ∈ Finset.univ) : Integrable (f i) σ := by
    have hc : Continuous (f i) := by unfold f gap Energy dot expPot;fun_prop
    have h := hc.continuousOn.integrableOn_compact (μ := σ)
      (isCompact_Icc (a := a) (b := b))
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hae] at h
  calc
    0 < δ := hδ
    _ = ∫ _ : ℝ,δ ∂σ := by simp
    _ ≤ ∫ x,∑ i,f i x ∂σ := by
      apply integral_mono_ae (integrable_const _) (integrable_finsetSum _ hi)
      apply hae.mono
      intro x hx
      have h := he x hx
      rw [mul_comm] at h
      have e := (le_inv_mul_iff₀ (Real.exp_pos x)).mpr h
      rw [← Real.exp_neg,Finset.mul_sum] at e
      exact e.trans_eq (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)
    _ = ∑ i,∫ x,f i x ∂σ := integral_finsetSum _ hi
    _ ≤ ∑ i,p i * v := by
      apply Finset.sum_le_sum
      intro i _
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hg _ (hp i).2) (hp i).1.le
    _ = v := by rw [← Finset.sum_mul,hs,one_mul]

end M222Aux

open M222Aux

theorem verifiedM222 (hM205 : M205) (hM206 : M206) (hM228 : M228) (hM221 : M221) : M222 := by
  intro n X K a b v hn hX hK ha hab hgame
  have h := compress hM205 hn hX hK ha hab hgame
  refine ⟨fun hv => ?_,fun hv => ?_,?_⟩
  · simpa only [budget,ite_eq_right hv.ne'] using h hv.le
  · subst v
    simpa [budget] using h le_rfl
  · rintro ⟨k,δ,hδ,hr⟩
    exact M222Aux.reverse hgame hδ hr

end Sphere.Proofs
