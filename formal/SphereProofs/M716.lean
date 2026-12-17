import SphereTasks.Part7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M716Work
noncomputable section
variable {n : ℕ} {X Y : Points n} {u v : E}


private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]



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



private lemma conj (Q : O) (u x : E) :
    Q (reflection u x) = reflection (Q u) (Q x) := by
  rw [reflection,reflection,map_sub,map_smul,Q.inner_map_map]

private lemma range_eq (Q : O) (σ : Equiv.Perm (Fin n)) (e : ∀ i, Q (X (σ i))=Y i) :
    Q '' Set.range X = Set.range Y := by
  rw [←Function.Surjective.range_comp σ.surjective X,←Set.range_comp]
  exact congrArg Set.range (funext e)

private lemma mirror_map (Q : O) (h : Q '' Set.range X=Set.range Y)
    (m : Mirror X u) : Mirror Y (Q u) := by
  refine ⟨(Q.norm_map u).trans m.1,?_⟩
  unfold Preserves
  rw [←h,Set.image_image]
  simp_rw [←conj]
  rw [←Set.image_image,m.2]

private lemma pull (Q : O) (σ : Equiv.Perm (Fin n)) (e : ∀ i, Q (X (σ i))=Y i)
    (h : Perpendicular Y (Q u) v) : Perpendicular X u (Q.symm v) := by
  have hi := range_eq Q σ e
  have he : Q.symm '' Set.range Y = Set.range X := by
    rw [←hi,Set.image_image]
    simp
  refine ⟨mirror_map Q.symm he h.1,?_⟩
  rw [←Q.inner_map_map,Q.apply_symm_apply,h.2]

private lemma yMirror (a b m : ℝ) :
    Perpendicular (oneFixed a b m 0 0 0) mirrorNormal (xyz 0 1 0) := by
  let v := xyz 0 1 0
  let X := oneFixed a b m 0 0 0
  have hv : ‖v‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,ip]
    norm_num [v,xyz]
  refine ⟨⟨hv,?_⟩,by simp [ip,mirrorNormal,xyz]⟩
  let σ : Fin 7 → Fin 7 := ![0,1,2,5,6,3,4]
  have hi (i : Fin 7) : σ (σ i)=i := by fin_cases i <;> rfl
  have hs : Function.Surjective σ := fun i => ⟨σ i,hi i⟩
  have flip (x y z : ℝ) : reflection (xyz 0 1 0) (xyz x y z) = xyz x (-y) z := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [reflection,ip,xyz] <;> ring
  have he : reflection v ∘ X=X ∘ σ := by
    funext i
    fin_cases i <;> simp [X,v,σ,oneFixed,pairPoint,pairBack,flip]
  change reflection v '' Set.range X=Set.range X
  rw [←Set.range_comp,he,Function.Surjective.range_comp hs]

private lemma data {a b m h k d : ℝ} (hr : sevenRegion a b m h k d 0.28) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 < m ∧ -a ≤ b-d ∧ sevenRegion a b m h k d 0.30 := by
  obtain ⟨hc,hs⟩ := hr
  rcases hs with hw|hw
  · have h0 : sevenRegion a b m h k d 0.30 := ⟨hc,Or.inl hw⟩
    obtain ⟨_,_,ha,hb,hm,_,_,hd⟩ := hw
    exact ⟨by linarith,hb,by linarith,by linarith [(abs_le.mp hd).2],h0⟩
  · obtain ⟨h₁,h₂,ha,hb,hm,hh,hk,hd⟩ := hw
    exact ⟨by linarith [ha.1],by linarith [hb.1],by linarith [hm.1],
      by linarith [ha.1,hb.1,(abs_le.mp hd).2],
      hc,Or.inr ⟨h₁,h₂,ha,⟨hb.1,by linarith [hb.2]⟩,hm,hh,hk,hd⟩⟩

private lemma zero (h₁ : M711) (h₃ : M713) (h₄ : M714) (h₅ : M715)
    {f : ℝ → ℝ} {a b m h k d : ℝ} (hf : ShiftSeries f)
    (hr : sevenRegion a b m h k d 0.28) (hh : 0 ≤ h)
    (hp : pairedCritical f (oneFixed a b m h k d)) :
    h=0 ∧ k=0 ∧ d=0 := by
  obtain ⟨ha,hb,hm,he,hr'⟩ := data hr
  obtain ⟨hd,hk⟩ := h₃ _ _ _ _ _ _ _ hf hr hp
  obtain ⟨_,hsec,hzero⟩ := h₁ _ _ _ _ _ _ _ hf hr.1 hp
  suffices ht : h+k ≤ 0 by
    exact ⟨by linarith,by linarith,hzero (by linarith) (by linarith) hm⟩
  by_contra! ht
  have H : 0 < 2*m*d-a*h-2*b*k := by
    by_contra! hn
    exact h₄ _ _ _ _ _ _ _ hf hr hd hk ht hn hp
  have hd' : 0 < d := by
    by_contra! hn
    nlinarith only [H,mul_nonpos_of_nonneg_of_nonpos hm.le hn,mul_nonneg ha hh,mul_nonneg hb hk]
  have hl : h < 2*k := by
    by_contra! hl
    nlinarith only [H,hsec hd' hk hl he,mul_le_mul_of_nonneg_left hl ha]
  obtain ⟨σ,hp,hq⟩ := hp
  obtain ⟨γ,r,hγ,hg,hh',hr₀,hr₁⟩ := h₅ _ _ _ _ _ _ _ hf hr' hd' hl H σ hp
  exact hr₀.ne ((hq γ hγ hg hh').unique hr₁)

end
end M716Work
open M716Work

theorem verifiedM716 (hM710 : M710) (hM711 : M711) (hM712 : M712) (hM713 : M713) (hM714 : M714) (hM715 : M715) : M716 := by
  intro f X u σ hf hx hm hn hp hs he
  obtain ⟨Q,τ,a,b,m,h,k,d,hu,hy,hsort,hc⟩ := hM710 _ _ _ _ hf hx hm hn hp hs
  have hsh : shape (oneFixed a b m h k d)=shape X :=
    (shape_eq_iff _ _).mpr ⟨Q,τ,fun i => (hy i).symm⟩
  have hr := hM712 f a b m h k d hf hsort hc ((energy_eq hsh f).trans_le he)
  obtain ⟨rfl,rfl,rfl⟩ := zero hM711 hM713 hM714 hM715 hf hr hsort.2.1 hc
  refine ⟨Q.symm (xyz 0 1 0),pull Q τ hy ?_⟩
  rw [hu]
  exact yMirror _ _ _

end Sphere.Proofs
