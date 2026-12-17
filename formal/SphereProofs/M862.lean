import SphereTasks.Part8C
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M862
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

private theorem compress {X v u} (h0 : ∀ i, form X v u i i = 0)
    {z w} (hz : z ∈ kernelSet7 X) (hw : w ∈ kernelSet7 X) :
    edgeBilinear (matrix X v u) z w = 2*⟪∑ i, z i • v i,∑ i, w i • v i⟫ := by
  unfold matrix
  rw [unpack _ (symm _ _ _) h0]
  simp only [form,mul_add,show ∀ a b : ℝ, a*(2*b) = 2*(a*b) from fun a b => by ring,
    Finset.sum_add_distrib,← Finset.mul_sum]
  change ∑ i, z i • X i = 0 at hz
  change ∑ i, w i • X i = 0 at hw
  rw [prod,prod,prod,hz,hw]
  simp

end

end M862

theorem verifiedM862 (hM854 : M854) (hM855 : M855) : M862 := by
  intro X _ hp v hv hd
  obtain ⟨u,h0,hu⟩ := M862.accel hM854 hp hv hd
  exact ⟨M862.matrix X v u,hu,fun _ hz _ hw => M862.compress h0 hz hw⟩

end Sphere.Proofs
