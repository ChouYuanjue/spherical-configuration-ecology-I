import SphereTasks.Part7
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M724Work
noncomputable section
variable {X Y : Points 8} {u v : E}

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

private def kernel (V : ℝ → ℝ) (t : ℝ) := V (2-2*t)

private lemma chord_eq (V : ℝ → ℝ) (hu : UnitPoints X) :
    Energy (chord V) X = Energy (dot (kernel V)) X := by
  unfold Energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chord,dot,kernel,norm_sub_sq_real,hu,hu]
  congr 1
  ring

private lemma transport (hx : Realizable X) (h : shape X=shape Y) : Realizable Y := by
  obtain ⟨V,hv,⟨hi,hu⟩,hm⟩ := hx
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp h.symm
  have h₁ : Function.Injective Y := by
    intro i j e
    rw [hσ,hσ] at e
    exact σ.injective (hi (Q.injective e))
  have h₂ : UnitPoints Y := by
    intro i
    rw [hσ,Q.norm_map,hu]
  refine ⟨V,hv,⟨h₁,h₂⟩,fun Z hz => le_trans (le_of_eq ?_) (hm Z hz)⟩
  rw [chord_eq V h₂,chord_eq V hu]
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [hσ,Q.inner_map_map]
  have he (i : Fin 8) : ∑ j, kernel V ⟪X (σ i),X (σ j)⟫ =
      ∑ j, kernel V ⟪X (σ i),X j⟫ :=
    Equiv.sum_comp σ (fun j => kernel V ⟪X (σ i),X j⟫)
  simp_rw [he]
  exact Equiv.sum_comp σ (fun i => (∑ j, kernel V ⟪X i,X j⟫)-kernel V ⟪X i,X i⟫)



private lemma conj (Q : O) (u x : E) :
    Q (reflection u x) = reflection (Q u) (Q x) := by
  rw [reflection,reflection,map_sub,map_smul,Q.inner_map_map]

private lemma range_eq (Q : O) (σ : Equiv.Perm (Fin 8)) (e : ∀ i, Q (X (σ i))=Y i) :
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

private lemma pull (Q : O) (σ : Equiv.Perm (Fin 8)) (e : ∀ i, Q (X (σ i))=Y i)
    (h : Perpendicular Y (Q u) v) : Perpendicular X u (Q.symm v) := by
  have hi := range_eq Q σ e
  have he : Q.symm '' Set.range Y = Set.range X := by
    rw [←hi,Set.image_image]
    simp
  refine ⟨mirror_map Q.symm he h.1,?_⟩
  rw [←Q.inner_map_map,Q.apply_symm_apply,h.2]

private lemma fixed_eq (Q : O) (e : Q '' Set.range X=Set.range Y) (u : E) :
    Q '' fixed X u = fixed Y (Q u) := by
  ext y
  obtain ⟨x,rfl⟩ := Q.surjective y
  have hm (S : Set E) : Q x ∈ Q '' S ↔ x ∈ S := by
    constructor
    · rintro ⟨z,hz,he⟩
      rwa [←Q.injective he]
    · exact Set.mem_image_of_mem _
  rw [hm]
  simp only [fixed,Set.mem_ofPred_eq,←e,hm,
    ←conj,Q.injective.eq_iff]

private lemma normal (u : E) (hu : ‖u‖=1) : ∃ Q : O, Q u=mirrorNormal := by
  have hn : ‖mirrorNormal‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,ip]
    norm_num [mirrorNormal,xyz]
  exact ⟨(Submodule.span ℝ ({u-mirrorNormal} : Set E))ᗮ.reflection,
    Submodule.reflection_sub (hu.trans hn.symm)⟩

private lemma spectrum (hr : Realizable X) : ∃ f, Spectrum f ∧ Minimum (dot f) X := by
  obtain ⟨V,hv,hx,hm⟩ := hr
  refine ⟨kernel V,⟨V,hv,0,fun _ _ => (add_zero _).symm⟩,hx,?_⟩
  intro Y hy
  rw [←chord_eq V hx.2,←chord_eq V hy.2]
  exact hm Y hy

private lemma moved (Q : O) (σ : Equiv.Perm (Fin 8)) (e : ∀ i, Q (X (σ i))=Y i)
    (hr : Realizable X) (hu : Mirror X u) :
    Realizable Y ∧ Mirror Y (Q u) ∧ (fixed Y (Q u)).ncard=(fixed X u).ncard := by
  have he := range_eq Q σ e
  have hs : shape Y=shape X := (shape_eq_iff _ _).mpr ⟨Q,σ,fun i => (e i).symm⟩
  exact ⟨transport hr hs.symm,mirror_map Q he hu,by
    rw [←fixed_eq Q he,Set.ncard_image_of_injective _ Q.injective]⟩

private lemma back (Q : O) (σ : Equiv.Perm (Fin 8)) (e : ∀ i, Q (X (σ i))=Y i)
    (h : otherFour Y (Q u)) : otherFour X u := by
  obtain ⟨v,hv,hf⟩ := h
  refine ⟨Q.symm v,pull Q σ e hv,?_⟩
  have he := range_eq Q σ e
  apply Set.image_injective.mpr Q.injective
  rw [fixed_eq Q he,Q.apply_symm_apply,hf,Set.image_sdiff Q.injective,he,fixed_eq Q he]

private def Bad (X : Points 8) (u : E) :=
  Realizable X ∧ Mirror X u ∧ (fixed X u).ncard=4 ∧ ¬otherFour X u

private lemma move (Q : O) (σ : Equiv.Perm (Fin 8)) (e : ∀ i, Q (X (σ i))=Y i)
    (h : Bad X u) (hu : Q u=mirrorNormal) : Bad Y mirrorNormal := by
  obtain ⟨hr,hm,hf⟩ := moved Q σ e h.1 h.2.1
  rw [←hu]
  exact ⟨hr,hm,hf.trans h.2.2.1,fun ho => h.2.2.2 (back Q σ e ho)⟩

private lemma initial (h : M719) (hbad : Bad X mirrorNormal) :
    topEdgeLimits X ∧ ¬compareFromFive X ∧ ∃ f, Spectrum f ∧ mirrorCritical8 f X := by
  obtain ⟨f,hf,hm⟩ := spectrum hbad.1
  obtain ⟨hl,hc,hn⟩ := h f X hf hm hbad.2.1 (Or.inl hbad.2.2)
  exact ⟨hl,hn,f,hf,hc⟩

private lemma complement (a b u v : ℝ) (hc : Configuration (fourFixed a b u v 0 0 0)) :
    otherFour (fourFixed a b u v 0 0 0) mirrorNormal := by
  let X := fourFixed a b u v 0 0 0
  let y := xyz 0 1 0
  have hy : ‖y‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,ip]
    norm_num [y,xyz]
  let σ : Fin 8 → Fin 8 := ![0,1,2,3,5,4,7,6]
  let τ : Fin 8 → Fin 8 := ![1,0,3,2,4,5,6,7]
  have hs : Function.Surjective σ := fun i => ⟨σ i,by fin_cases i <;> rfl⟩
  have ey (x z w : ℝ) : reflection y (xyz x z w) = xyz x (-z) w := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [reflection,ip,xyz,y]
    ring
  have ez (x z w : ℝ) : reflection mirrorNormal (xyz x z w) = xyz x z (-w) := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [reflection,ip,xyz,mirrorNormal]
    ring
  have tz (x y z : ℝ) : turn 0 1 1 (xyz x y z)=xyz x y z := by simp [turn,xyz]
  have ry (i : Fin 8) : reflection y (X i) = X (σ i) := by
    fin_cases i <;> simp [X,σ,fourFixed,tz,ey]
  have rz (i : Fin 8) : reflection mirrorNormal (X i) = X (τ i) := by
    fin_cases i <;> simp [X,τ,fourFixed,tz,ez]
  have he : reflection y ∘ X=X ∘ σ := funext ry
  refine ⟨y,⟨⟨hy,?_⟩,by simp [ip,mirrorNormal,y,xyz]⟩,?_⟩
  · change reflection y '' Set.range X=Set.range X
    rw [←Set.range_comp,he,Function.Surjective.range_comp hs]
  · change fixed X y = Set.range X \ fixed X mirrorNormal
    ext x
    by_cases hx : x ∈ Set.range X
    · obtain ⟨i,rfl⟩ := hx
      have h : Function.Injective X := hc.1
      simp only [fixed,Set.mem_ofPred_eq,Set.mem_sdiff,Set.mem_range_self,true_and,
        ry,rz,h.eq_iff]
      fin_cases i <;> decide
    · exact ⟨fun h => (hx h.1).elim,fun h => (hx h.1).elim⟩

private lemma small_region {a b u v x y z : ℝ} (hn : cubeNeighborhood a b u v x y z)
    (hs : fourSmall a b u v x y z) : fourCriticalRegion a b u v x y z := by
  obtain ⟨_,hx,hy,hz,he⟩ := hn
  have h₁ : 1/2 < 1/√3 := by
    rw [lt_div_iff₀ (by positivity : 0 < √3)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have h₂ : 1/√3 < 3/4 := by
    rw [div_lt_iff₀ (by positivity : 0 < √3)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have H (t) (h : t ∈ ({a,b,u,v} : Set ℝ)) : 0 < t ∧ t < 1 := by
    obtain ⟨hl,hr⟩ := abs_le.mp (he t h)
    constructor <;> linarith
  have hπ : (1:ℝ) ≤ π/2 := by
    simpa using Real.sin_le (show 0 ≤ π/2 by positivity)
  have hab : b<a := sub_pos.mp hs.1
  exact ⟨(H b (by simp)).1,hab,(H a (by simp)).2,(H u (by simp)).1,(H u (by simp)).2,
    (H v (by simp)).1,(H v (by simp)).2,by linarith,
    by linarith,by linarith,Or.inl hs⟩

private lemma region (h₂ : M722) (h₃ : M723) {a b u v x y z : ℝ}
    (ha : fourAngles a b u v x y z) (hc : Configuration (fourFixed a b u v x y z))
    (hl : topEdgeLimits (fourFixed a b u v x y z))
    (hn : ¬compareFromFive (fourFixed a b u v x y z)) :
    fourCriticalRegion a b u v x y z := by
  rcases h₃ _ _ _ _ _ _ _ ha hc hl with h|h|⟨hcube,hlo⟩
  · exact h
  · exact (hn h).elim
  rcases h₂ _ _ _ _ _ _ _ hcube with h|hhi
  · exact small_region hcube h
  apply False.elim
  apply hn
  refine ⟨0.282,by norm_num,by norm_num,?_⟩
  intro n hn
  rcases lt_or_ge n 64 with h|h
  · exact hlo n hn h
  · exact (hhi n _ h (le_max_left _ _) le_rfl).le

end
end M724Work
open M724Work

theorem verifiedM724 (hM719 : M719) (hM720 : M720) (hM721 : M721) (hM722 : M722) (hM723 : M723) : M724 := by
  intro X w hr hm hn
  by_contra ho
  have bad : Bad X w := ⟨hr,hm,hn,ho⟩
  obtain ⟨P,hP⟩ := normal w hm.1
  let Y : Points 8 := fun i => P (X i)
  have hY : Bad Y mirrorNormal := move P (Equiv.refl _) (fun _ => rfl) bad hP
  have hl := (initial hM719 hY).1.1
  have hc : Configuration Y := hY.1.choose_spec.2.1
  obtain ⟨Q,σ,a,b,u,v,x,y,z,hQ,eq,ha⟩ :=
    hM720 Y mirrorNormal hc hl hY.2.1 hY.2.2.1
  have hZ := move Q σ eq hY hQ
  obtain ⟨ht,hno,f,hf,hm'⟩ := initial hM719 hZ
  have hc' : Configuration (fourFixed a b u v x y z) := hZ.1.choose_spec.2.1
  obtain ⟨rfl,rfl,rfl⟩ :=
    hM721 _ _ _ _ _ _ _ _ hf (region hM722 hM723 ha hc' ht hno) hc' hm'
  exact hZ.2.2.2 (complement a b u v hc')

end Sphere.Proofs
