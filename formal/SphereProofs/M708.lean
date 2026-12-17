import SphereTasks.Part7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M708Work
open Real Classical
noncomputable section
variable {X Y : Points 8} {a b c d : ℝ} {f : ℝ → ℝ}

private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

private lemma radius_neg (z : ℝ) : rimRadius (-z) = rimRadius z := by simp [rimRadius]

private lemma ordered {n : ℕ} (X : Points n) (f : ℝ → ℝ) :
    2 * Energy (dot f) X = ∑ i, ((∑ j, f ⟪X i,X j⟫)-f ⟪X i,X i⟫) := by
  let g := fun i j : Fin n => if i < j then f ⟪X i,X j⟫ else 0
  have e : Energy (dot f) X = ∑ i, ∑ j, g i j := by
    simp only [Energy,dot,Finset.sum_filter,g]
  have rev : Energy (dot f) X = ∑ i, ∑ j, g j i := by rw [e,Finset.sum_comm]
  rw [two_mul]
  conv_lhs => lhs;rw [e]
  conv_lhs => rhs;rw [rev]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  have eq : f ⟪X i,X i⟫ = ∑ j, if i=j then f ⟪X i,X j⟫ else 0 := by simp
  conv_rhs => rhs;rw [eq]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [g,h,h.not_gt,h.ne]
  · simp [g]
  · simp [g,h,h.not_gt,h.ne',real_inner_comm (X i) (X j)]

private lemma energy_eq {n : ℕ} {X Y : Points n} (e : shape X=shape Y) (f : ℝ → ℝ) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff X Y).mp e
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [hσ,Q.inner_map_map]
  have he (i : Fin n) : ∑ j, f ⟪Y (σ i),Y (σ j)⟫ =
      ∑ j, f ⟪Y (σ i),Y j⟫ :=
    Equiv.sum_comp σ (fun j => f ⟪Y (σ i),Y j⟫)
  simp_rw [he]
  exact Equiv.sum_comp σ (fun i => (∑ j, f ⟪Y i,Y j⟫)-f ⟪Y i,Y i⟫)

private lemma max_eq {n : ℕ} {X Y : Points n} {q : ℝ} (e : shape X=shape Y) (h : MaxLe X q) :
    MaxLe Y q := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp e.symm
  intro i j hij
  rw [hσ,hσ,Q.inner_map_map]
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with k|k
  · exact h _ _ k
  · rw [real_inner_comm]
    exact h _ _ k

private def swapAxes : E →ₗ[ℝ] E where
  toFun w := xyz (w 1) (w 0) (w 2)
  map_add' x y := by apply PiLp.ext;intro i;fin_cases i <;> rfl
  map_smul' r x := by apply PiLp.ext;intro i;fin_cases i <;> rfl
private def swapO : O :=
  let T : E →ₗᵢ[ℝ] E := ⟨swapAxes,fun w => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,ip,ip]
    simp [swapAxes,xyz,add_comm]⟩
  T.toLinearIsometryEquiv rfl


private lemma symmetry (Q : O) (σ : Fin 8 → Fin 8) (hσ : ∀ i, σ (σ i)=i)
    (h : ∀ i, X i = Q (Y (σ i))) : shape X=shape Y :=
  (shape_eq_iff X Y).mpr ⟨Q,⟨σ,σ,hσ,hσ⟩,h⟩

private lemma swap (a b c d : ℝ) :
    shape (signedHeights a b c d) = shape (signedHeights c d a b) := by
  apply symmetry swapO ![4,5,6,7,0,1,2,3]
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> rfl

private lemma reverse (a b c d : ℝ) :
    shape (signedHeights a b c d) = shape (signedHeights b a d c) := by
  apply symmetry (LinearIsometryEquiv.neg ℝ) ![3,2,1,0,7,6,5,4]
  · intro i;fin_cases i <;> rfl
  · intro i
    apply PiLp.ext
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [signedHeights,fourHeights,xyz,radius_neg]

private def Data (f : ℝ → ℝ) (a b c d : ℝ) := heightBox a b c d ∧
    MaxLe (signedHeights a b c d) (2/5) ∧ fourStationary f a b c d

private lemma exchanged (h : Data f a b c d) : Data f c d a b := by
  obtain ⟨⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩,hm,hs⟩ := h
  refine ⟨⟨hc,hd,ha,hb,hc',hd',ha',hb'⟩,max_eq (swap ..) hm,?_⟩
  intro C D A B
  have e (t : ℝ) := energy_eq (swap (a+t*A) (b+t*B) (c+t*C) (d+t*D)) f
  simpa only [e] using hs A B C D

private lemma reversed (h : Data f a b c d) : Data f b a d c := by
  obtain ⟨⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩,hm,hs⟩ := h
  refine ⟨⟨hb,ha,hd,hc,hb',ha',hd',hc'⟩,max_eq (reverse ..) hm,?_⟩
  intro B A D C
  have e (t : ℝ) := energy_eq (reverse (a+t*A) (b+t*B) (c+t*C) (d+t*D)) f
  simpa only [e] using hs A B C D

private lemma largest (h₆ : M706) (h₇ : M707) (hf : Spectrum f) (h : Data f a b c d)
    (hab : b ≤ a) (had : d ≤ a) : a=d ∧ b=c := by
  have hcd : c ≤ d := by
    by_contra! h'
    exact h₆ f a b c d hf h.1 h.2.1 (by linarith) (Or.inl ⟨hab,h'.le⟩) h.2.2
  have hbc : b ≤ c := by
    by_contra! h'
    exact h₇ f a b c d hf h.1 h.2.1 hab hcd had h' h.2.2
  have e : a-b+c-d ≤ 0 := by
    by_contra! h'
    exact h₆ f a b c d hf h.1 h.2.1 h' (Or.inr ⟨hab,hcd,had,hbc⟩) h.2.2
  constructor <;> linarith

private lemma equal (h₆ : M706) (h₇ : M707) (hf : Spectrum f) (h : Data f a b c d) :
    a=d ∧ b=c := by
  have pos {a b c d : ℝ} (h : Data f a b c d) (he : max b d ≤ max a c) :
      a=d ∧ b=c := by
    rcases le_total c a with hca|hca
    · rw [max_eq_left hca] at he
      exact largest h₆ h₇ hf h (le_max_left _ _ |>.trans he) (le_max_right _ _ |>.trans he)
    · rw [max_eq_right hca] at he
      have k := largest h₆ h₇ hf (exchanged h) (le_max_right _ _ |>.trans he)
        (le_max_left _ _ |>.trans he)
      exact ⟨k.2.symm,k.1.symm⟩
  rcases le_total (max b d) (max a c) with e|e
  · exact pos h e
  · have k := pos (reversed h) e
    exact ⟨k.2,k.1⟩

private lemma extra (a b : ℝ) : Preserves (signedHeights a b b a) (turn (π/2) 1 (-1)) := by
  let σ : Fin 8 → Fin 8 := ![6,7,4,5,3,2,1,0]
  let X := signedHeights a b b a
  have step (i : Fin 8) : turn (π/2) 1 (-1) (X i)=X (σ i) := by
    fin_cases i <;> simp [σ,X,signedHeights,fourHeights,xyz,turn,radius_neg]
  have surj : Function.Surjective σ := by
    intro i
    exact ⟨σ (σ (σ i)),by fin_cases i <;> rfl⟩
  change _ '' Set.range X = _
  rw [←Set.range_comp]
  have e : (turn (π/2) 1 (-1)) ∘ X = X ∘ σ := funext step
  rw [e]
  exact Function.Surjective.range_comp surj X

end
end M708Work
open M708Work

theorem verifiedM708 (hM706 : M706) (hM707 : M707) : M708 := by
  intro f a b c d hf hbox hm hs
  obtain ⟨rfl,rfl⟩ := equal hM706 hM707 hf (show Data f a b c d from ⟨hbox,hm,hs⟩)
  exact ⟨rfl,rfl,extra _ _⟩

end Sphere.Proofs
