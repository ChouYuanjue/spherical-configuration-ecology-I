import SphereTasks.Part8C
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M856
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
variable {n : ℕ}

private theorem edge_sum (g : Fin n → Fin n → ℝ) :
    (∑ e : ChordIndex n, g e.val.1 e.val.2) =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
  let p := fun e : Fin n × Fin n => e.1 < e.2
  have h := Finset.sum_subtype (p:=p) (F:=inferInstanceAs (Fintype (ChordIndex n)))
    (Finset.univ.filter p) (by intro e; simp) (fun e => g e.1 e.2)
  rw [← h,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Finset.sum_filter]


private theorem group_eq {X : Points 7} {b : EdgeSpace 7}
    (hb : b ∈ edgeClasses X) (i j) (h : gramEdges X i = gramEdges X j) : b i = b j := by
  induction hb using Submodule.span_induction with
  | mem b hb => exact hb i j h
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha,hb]
  | smul _ _ _ h => simp [h]

private def form (X v u : Points 7) (i j : Fin 7) :=
  ⟪u i,X j⟫ + ⟪X i,u j⟫ + 2*⟪v i,v j⟫
private def matrix (X v u : Points 7) : EdgeSpace 7 :=
  fun e => form X v u e.val.1 e.val.2
private theorem symm (X v u : Points 7) (i j) : form X v u i j = form X v u j i := by
  unfold form
  rw [real_inner_comm (u i),real_inner_comm (X i),real_inner_comm (v i)]
  ring

private theorem second {g h : ℝ → E} {v w : E}
    (hg : ContDiffAt ℝ 2 g 0) (hh : ContDiffAt ℝ 2 h 0)
    (hv : HasDerivAt g v 0) (hw : HasDerivAt h w 0) :
    deriv (deriv (fun t => ⟪g t,h t⟫)) 0 =
      ⟪deriv (deriv g) 0,h 0⟫ + ⟪g 0,deriv (deriv h) 0⟫ + 2*⟪v,w⟫ := by
  have he : deriv (fun t => ⟪g t,h t⟫) =ᶠ[𝓝 (0:ℝ)]
      (fun t => ⟪g t,deriv h t⟫ + ⟪deriv g t,h t⟫) := by
    filter_upwards [hg.eventually (by norm_num),hh.eventually (by norm_num)] with t ht hu
    exact (HasDerivAt.inner ℝ (ht.differentiableAt (by norm_num)).hasDerivAt
      (hu.differentiableAt (by norm_num)).hasDerivAt).deriv
  have h1 : ContDiffAt ℝ 1 (deriv g) 0 := hg.derivWithin (by norm_num)
  have h2 : ContDiffAt ℝ 1 (deriv h) 0 := hh.derivWithin (by norm_num)
  have hd := (HasDerivAt.inner ℝ hv (h2.differentiableAt (by norm_num)).hasDerivAt).fun_add
    (HasDerivAt.inner ℝ (h1.differentiableAt (by norm_num)).hasDerivAt hw)
  rw [he.deriv_eq,hd.deriv,hv.deriv,hw.deriv]
  ring

private theorem accel (hM : M854) {X : Points 7} (h : persistentAt X) {v}
    (hv : Tangent X v) (hd : edgeVelocity X v ∈ edgeClasses X) :
    ∃ u : Points 7, (∀ i, form X v u i i = 0) ∧ matrix X v u ∈ edgeClasses X := by
  obtain ⟨m,U,Y,f,a,hY,hs,he⟩ := h
  have hh := (hM 7 m U Y f hY a hs).2
  rw [← he] at hh
  obtain ⟨γ,h0,hγ,hc,hg⟩ := hh v hv hd
  let g := fun i t => γ t i
  let u := fun i => deriv (deriv (g i)) 0
  have h2 (i j) : deriv (deriv (fun t => ⟪g i t,g j t⟫)) 0 = form X v u i j := by
    have hf := second (contDiffAt_pi.mp hc i) (contDiffAt_pi.mp hc j)
      (hasDerivAt_pi.mp hγ i) (hasDerivAt_pi.mp hγ j)
    simpa only [form,u,g,h0] using hf
  refine ⟨u,?_,Submodule.subset_span ?_⟩
  · intro i
    have heq : (fun t => ⟪g i t,g i t⟫) =ᶠ[𝓝 (0:ℝ)] (fun _ => (1:ℝ)) := by
      filter_upwards [hg] with t ht
      simp only [g,real_inner_self_eq_norm_sq,ht.1.2 i,one_pow]
    rw [← h2,heq.deriv.deriv_eq]
    simp
  · intro e l hel
    have heq : (fun t => ⟪g e.val.1 t,g e.val.2 t⟫) =ᶠ[𝓝 (0:ℝ)]
        (fun t => ⟪g l.val.1 t,g l.val.2 t⟫) :=
      hg.mono fun _ ht => group_eq ht.2 _ _ hel
    unfold matrix
    rw [← h2,← h2,heq.deriv.deriv_eq]

private theorem unpack (F : Fin 7 → Fin 7 → ℝ) (hf : ∀ i j, F i j = F j i)
    (h0 : ∀ i, F i i = 0) (z w : Vec 7) :
    edgeBilinear (fun e => F e.val.1 e.val.2) z w =
      ∑ i, ∑ j, z i * w j * F i j := by
  let p := fun i j => if i < j then z i*w j*F i j else 0
  let q := fun i j => if i < j then z j*w i*F i j else 0
  have he (i j) : z i*w j*F i j = p i j + q j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [p,q,h,h.not_gt]
    · simp [p,q,h0]
    · simp [p,q,h,h.not_gt,hf j i]
  have hh : ∑ i, ∑ j, z i*w j*F i j = ∑ i, ∑ j, (p i j+q j i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he _ _
  simp only [Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (f:=fun i j => q j i),← Finset.sum_add_distrib] at hh
  unfold edgeBilinear
  rw [edge_sum (fun i j => F i j*(z i*w j+z j*w i)),hh]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold p q
  split <;> ring

private theorem prod (A B : Points 7) (z w : Vec 7) :
    (∑ i, ∑ j, z i*w j*⟪A i,B j⟫) = ⟪∑ i, z i • A i,∑ i, w i • B i⟫ := by
  rw [sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]


private abbrev I := Fin 7
private theorem kernel (hm : M855) {X} (h : smallSeven X)
    (i j k : I) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∃ z ∈ kernelSet7 X, z i = 1 ∧ z j = 1 ∧ z k = 0 := by
  let S : Finset (Fin 7) := {k,i,j}ᶜ
  have hs : S.card = 4 := by simp [S,Finset.card_compl,hij,hki,hkj]
  let e : Fin 4 ≃ ↥S := Fintype.equivOfCardEq (by simp [hs])
  let f := fun u => (e u).val
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  have he (u) : f u ≠ k ∧ f u ≠ i ∧ f u ≠ j := by
    have ht := (e u).property
    simpa [S,f] using ht
  have hw := (hm X h).2.1 f hi
  have hb : -(X i+X j) ∈ Submodule.span ℝ (Set.range (X ∘ f)) := by
    unfold FullRank at hw
    rw [hw]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hb
  obtain ⟨c,hc⟩ := hb
  let z := fun t : Fin 7 =>
    (if i = t then (1:ℝ) else 0) + (if j = t then (1:ℝ) else 0) +
      ∑ u, if f u = t then c u else 0
  refine ⟨z,?_,?_,?_,?_⟩
  · change ∑ t, z t • X t = 0
    have hsum : ∑ t, (∑ u, if f u = t then c u else 0) • X t = -(X i+X j) := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      simpa [ite_smul,Function.comp_def] using hc
    simp only [z,add_smul,Finset.sum_add_distrib,hsum]
    simp [ite_smul]
  · simp [z,hij.symm,fun u => (he u).2.1]
  · simp [z,hij,fun u => (he u).2.2]
  · simp [z,hki.symm,hkj.symm,fun u => (he u).1]

private theorem isolate (hm : M855) {X} (h : smallSeven X) {e f : ChordIndex 7}
    (hne : e ≠ f) :
    ∃ z ∈ kernelSet7 X, z e.val.1 * z e.val.2 = 1 ∧ z f.val.1 * z f.val.2 = 0 := by
  have h1 := e.property
  have h2 := f.property
  have ho : (f.val.1 ≠ e.val.1 ∧ f.val.1 ≠ e.val.2) ∨
      (f.val.2 ≠ e.val.1 ∧ f.val.2 ≠ e.val.2) := by
    by_contra! hc
    apply hne
    apply Subtype.ext
    apply Prod.ext <;> omega
  rcases ho with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨z,hz,hi,hj,hk⟩ := kernel hm h _ _ _ h1.ne ha hb
    exact ⟨z,hz,by rw [hi,hj,one_mul],by rw [hk,zero_mul]⟩
  · obtain ⟨z,hz,hi,hj,hk⟩ := kernel hm h _ _ _ h1.ne ha hb
    exact ⟨z,hz,by rw [hi,hj,one_mul],by rw [hk,mul_zero]⟩

private theorem vanishes {X : Points 7} {z} (hz : z ∈ kernelSet7 X) {b}
    (hb : b ∈ gramTangent X) : edgeBilinear b z z = 0 := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨v,hv,rfl⟩ := hb
    have hf (i j) : edgeD X v i j = edgeD X v j i := by
      unfold edgeD
      rw [real_inner_comm (v i),real_inner_comm (X i),add_comm]
    have hg (i) : edgeD X v i i = 0 := by
      unfold edgeD
      rw [real_inner_comm (X i),hv,zero_add]
    unfold edgeVelocity
    rw [unpack (edgeD X v) hf hg]
    simp only [edgeD,mul_add,Finset.sum_add_distrib]
    change ∑ i, z i • X i = 0 at hz
    rw [prod,prod,hz]
    simp
  | zero => simp [edgeBilinear]
  | add _ _ _ _ hu hv =>
    simp [edgeBilinear,add_mul,Finset.sum_add_distrib] at hu hv ⊢
    linarith
  | smul c _ _ hb =>
    simp [edgeBilinear,mul_assoc,← Finset.mul_sum] at hb ⊢
    simp [hb]

private def diff (e f : ChordIndex 7) : EdgeSpace 7 :=
  Pi.single e (1:ℝ) - Pi.single f 1
private theorem pairing (e f : ChordIndex 7) (b : EdgeSpace 7) :
    edgeScalar (diff e f) b = b e - b f := by
  simp [diff,edgeScalar,sub_mul,Finset.sum_sub_distrib,Pi.single_apply,ite_mul]
private theorem not_mem (hm : M855) {X} (h : smallSeven X) {e f : ChordIndex 7}
    (hne : e ≠ f) : diff e f ∉ gramTangent X := by
  intro hd
  obtain ⟨z,hz,he,hf⟩ := isolate hm h hne
  have hv := vanishes hz hd
  simp [diff,edgeBilinear,sub_mul,Finset.sum_sub_distrib,Pi.single_apply,ite_mul] at hv
  linarith only [he,hf,hv]

private theorem zero {a : EdgeSpace 7} (ha : edgeScalar a a = 0) : a = 0 := by
  unfold edgeScalar at ha
  funext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (a j))).mp ha
      i (Finset.mem_univ _))

private theorem proper (hm : M855) {X} (h : smallSeven X)
    (hp : preservesClasses X (edgeClasses X)) {e f : ChordIndex 7}
    (hne : e ≠ f) (heq : gramEdges X e = gramEdges X f) :
    diff e f ∉ gramTangent X ⊔ edgeClasses X := by
  intro hd
  obtain ⟨v,hv,s,hs,he⟩ := Submodule.mem_sup.mp hd
  obtain ⟨w,hw,hws,hp'⟩ := hp s hs
  have hh : edgeScalar (diff e f) (s-w) = 0 := by
    rw [pairing,group_eq ((edgeClasses X).sub_mem hs hws) e f heq,sub_self]
  have h0 := hp' (v+w) ((gramTangent X).add_mem hv hw)
  have hu : s-w = 0 := by
    apply zero
    rw [←he] at hh
    rw [← hh,← sub_zero (edgeScalar (v+s) (s-w)),← h0]
    unfold edgeScalar
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  exact not_mem hm h hne (by rw [← he,sub_eq_zero.mp hu]; exact (gramTangent X).add_mem hv hw)

private theorem stress (hm : M855) {X} (h : smallSeven X)
    (hp : preservesClasses X (edgeClasses X)) (hr : (repeatedEdges X).Nonempty) :
    ∃ a, stressNull X a ∧ a ≠ 0 := by
  obtain ⟨e,f,hne,heq⟩ := hr
  obtain ⟨F,hF,hK⟩ := Submodule.exists_le_ker_of_notMem (proper hm h hp hne heq)
  let a : EdgeSpace 7 := fun j => F (Pi.single j 1)
  have hh (b : EdgeSpace 7) : edgeScalar a b = F b := by
    have hb : ∑ i, b i • (Pi.single i (1:ℝ) : EdgeSpace 7) = b := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    have ht := congrArg F hb
    simpa [edgeScalar,a,map_sum,mul_comm] using ht
  refine ⟨a,⟨fun b hb => ?_,fun b hb => ?_⟩,?_⟩
  · rw [hh]
    exact hK (Submodule.mem_sup_left hb)
  · rw [hh]
    exact hK (Submodule.mem_sup_right hb)
  · intro hz
    apply hF
    rw [← hh,hz]
    simp [edgeScalar]

end

end M856

theorem verifiedM856 (hM852 : M852) (hM854 : M854) (hM855 : M855) : M856 := by
  intro X hs hp hr
  constructor
  · obtain ⟨m,U,Y,f,a,hY,hg,rfl⟩ := hp
    exact M856.stress hM855 hs (hM852 7 _ U Y f hY a hg).1 hr
  intro a ha v hv hd
  obtain ⟨u,h0,hu⟩ := M856.accel hM854 hp hv hd
  let w := fun i => u i + ‖v i‖^2 • X i
  have hw : Tangent X w := by
    intro i
    have hh := h0 i
    unfold M856.form at hh
    rw [real_inner_comm (X i),real_inner_self_eq_norm_sq] at hh
    unfold w
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hs.1.2]
    linarith
  have he : edgeVelocity X w ∈ gramTangent X := Submodule.subset_span ⟨w,hw,rfl⟩
  have hsub := sub_eq_zero.mpr ((ha.2 _ hu).trans (ha.1 _ he).symm)
  rw [← hsub]
  unfold edgeScalar
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [M856.matrix,M856.form,edgeVelocity,edgeD,w,gramEdges,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

end Sphere.Proofs
