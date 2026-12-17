import SphereTasks.Part4
import SphereTasks.Part7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M735Work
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

private lemma polarUnit {z : ℝ} (hz : z^2 < 1) (a : ℝ) : ‖polar z a‖ = 1 := by
  have h : ⟪polar z a, polar z a⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    let r := Real.sqrt (1-z^2)
    change r*Real.cos a*(r*Real.cos a) + r*Real.sin a*(r*Real.sin a) + z*z = 1
    calc
      _ = r^2*(Real.cos a^2 + Real.sin a^2) + z^2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, Real.sq_sqrt (sub_nonneg.mpr hz.le)]; ring
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (polar z a)]

private lemma longitude {z a b : ℝ} (hz : z^2 < 1) (ha : a ∈ Set.Ico 0 (2*Real.pi))
    (hb : b ∈ Set.Ico 0 (2*Real.pi)) (e : polar z a = polar z b) : a = b := by
  have hr := (Real.sqrt_pos.mpr (sub_pos.mpr hz)).ne'
  have x : Real.cos a = Real.cos b := mul_left_cancel₀ hr (congrArg (fun p : E => p 0) e)
  have y : Real.sin a = Real.sin b := mul_left_cancel₀ hr (congrArg (fun p : E => p 1) e)
  have eq : Real.cos (a-b) = 1 := by
    rw [Real.cos_sub, x, y, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp eq
  have hlo : (-1 : ℝ) < k := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*Real.pi)
    rw [hk]
    linarith [ha.1, hb.2]
  have hhi : (k : ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*Real.pi)
    rw [hk]
    linarith [hb.1, ha.2]
  have h0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast hlo
    have : k < 1 := by exact_mod_cast hhi
    omega
  rw [h0, Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.mp hk.symm

private lemma config {h : ℝ} (hp : 0 < h) (hq : h < 1) :
    Configuration (antiprism h) := by
  have hs : Real.sqrt h ^ 2 < 1 := by rwa [Real.sq_sqrt hp.le]
  have hn : (-Real.sqrt h)^2 < 1 := by rwa [neg_sq]
  have pi := Real.pi_pos
  have pos := Real.sqrt_pos.mpr hp
  have top (i : Fin 8) (hi : i.val < 4) :
      (i.val:ℝ) * (Real.pi/2) ∈ Set.Ico 0 (2*Real.pi) := by
    have : (i.val:ℝ) < 4 := by exact_mod_cast hi
    exact ⟨by positivity, by nlinarith⟩
  have bot (i : Fin 8) :
      ((i.val-4 : ℕ):ℝ) * (Real.pi/2) + Real.pi/4 ∈ Set.Ico 0 (2*Real.pi) := by
    have : ((i.val-4 : ℕ):ℝ) ≤ 3 := by exact_mod_cast (show i.val-4 ≤ 3 by omega)
    exact ⟨by positivity, by nlinarith⟩
  constructor
  · intro i j e
    unfold antiprism at e
    split_ifs at e with hi hj hj
    · have eq := longitude hs (top i hi) (top j hj) e
      exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (by positivity : Real.pi/2 ≠ 0) eq))
    · have : Real.sqrt h = -Real.sqrt h := congrArg (fun p : E => p 2) e
      linarith
    · have : -Real.sqrt h = Real.sqrt h := congrArg (fun p : E => p 2) e
      linarith
    · have eq := longitude hn (bot i) (bot j) e
      have : i.val-4 = j.val-4 := Nat.cast_injective
        (mul_right_cancel₀ (by positivity : Real.pi/2 ≠ 0) (add_right_cancel eq))
      omega
  · intro i
    unfold antiprism
    split
    · exact polarUnit hs _
    · exact polarUnit hn _

private lemma back (Q : O) (σ : Equiv.Perm (Fin 8)) (e : ∀ i, Q (X (σ i))=Y i)
    (h : otherTwo Y (Q u)) : otherTwo X u := by
  obtain ⟨v,hv,hf,hd⟩ := h
  have he := range_eq Q σ e
  have eq : Q '' fixed X (Q.symm v) = fixed Y v := by rw [fixed_eq Q he,Q.apply_symm_apply]
  refine ⟨Q.symm v,pull Q σ e hv,?_,?_⟩
  · rw [←eq,Set.ncard_image_of_injective _ Q.injective] at hf
    exact hf
  · rw [←eq,←fixed_eq Q he] at hd
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp hd
      (Set.mem_image_of_mem Q hi) (Set.mem_image_of_mem Q hj)

private lemma adjacent (h₈ : M728) (h₄ : M428) (hc : Configuration X)
    (ha : adjacentFixed X) (ht : topEdgeLimits X) : compareFromFive X := by
  have hm : MaxLe X (121/200) := fun i j h => by linarith only [ht.1 i j h]
  have hs : hStar X ≤ 1/3 := sub_le_self _ (Real.sqrt_nonneg _)
  have hk := (h₄ X 0.325 (1/3) (by norm_num) le_rfl hs).2
  rw [min_self,max_eq_right (by norm_num : (0.325:ℝ) ≤ 1/3),
    min_eq_left (by norm_num : (0.325:ℝ) ≤ 1/3)] at hk
  exact ⟨0.325,by norm_num,le_rfl,fun k h => (hk k h).trans (h₈ X hc ha hm k h).le⟩

private lemma low {c a b m h k d : ℝ} (h₁ : M731)
    (hc : Configuration (twoFixed c a b m h k d)) (hw : twoNarrow c a b m h k d)
    (he : maxDot (twoFixed c a b m h k d) ≤ 0.280) :
    MaxLe (twoFixed c a b m h k d) 0.280 ∧ twoLow c a b m h k d := by
  let X := twoFixed c a b m h k d
  have hb : BddAbove (InnerValues X) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,j,_,rfl⟩
    have ht := abs_real_inner_le_norm (X i) (X j)
    rw [hc.2 i,hc.2 j,one_mul] at ht
    exact (abs_le.mp ht).2
  have hm : MaxLe X 0.280 := fun i j h =>
    (le_csSup hb (show ⟪X i,X j⟫ ∈ InnerValues X from ⟨i,j,h,rfl⟩)).trans he
  obtain ⟨_,bl,bu,hl,hu,hd,hk,hc',ha,_,h₀⟩ := hw
  refine ⟨hm,h₁ _ _ _ _ _ _ _ hc hm ⟨bl.le,bu.le⟩ ?_ ?_ ?_ ?_ hk.le hd.le⟩
  · rw [abs_sub_comm];exact hc'.le
  · rw [abs_sub_comm];exact ha.le
  · exact h₀.le.trans (by norm_num)
  · rw [abs_of_nonneg hl];exact hu.le

private lemma high (h₂ : M402) (h₄ : M734) {c a b m h k d : ℝ}
    (hr : Realizable (twoFixed c a b m h k d)) (hw : twoNarrow c a b m h k d)
    (hh : twoHigh c a b m h k d)
    (hn : ¬otherTwo (twoFixed c a b m h k d) mirrorNormal) : False := by
  let X := twoFixed c a b m h k d
  have hx : Configuration X := hr.choose_spec.2.1
  obtain ⟨v,hv,hv',all,strict⟩ :=
    h₄ _ _ _ _ _ _ _ hx hh (fun i j hij => (hw.1 i j hij).le) hn
  have chk (k : ℕ) :
      combinedTest X 0 (fun _ : Fin 1 => antiprism v) (fun _ => 1) k =
      (shiftSum X (k+1)-shiftSum (antiprism v) (k+1))/((k:ℝ)+1) := by
    simp [combinedTest,edgePowerD,edgeD]
  refine h₂ 8 1 X 0 (fun _ => antiprism v) (fun _ => 1) hx (by intro i;simp)
    (fun _ => ⟨config hv hv',zero_le_one⟩) ?_ ⟨3,?_⟩ hr
  · intro k
    rw [chk]
    exact div_nonneg (sub_nonneg.mpr (all _ (by omega))) (by positivity)
  · rw [chk]
    exact div_pos (sub_pos.mpr strict) (by positivity)

private lemma symmetrical (c a b m : ℝ) (hc : Configuration (twoFixed c a b m 0 0 0)) :
    otherTwo (twoFixed c a b m 0 0 0) mirrorNormal := by
  let X := twoFixed c a b m 0 0 0
  let y := xyz 0 1 0
  have hy : ‖y‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,ip]
    norm_num [y,xyz]
  let σ : Fin 8 → Fin 8 := ![1,0,2,3,6,7,4,5]
  let τ : Fin 8 → Fin 8 := ![0,1,3,2,5,4,7,6]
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
  have ry (i : Fin 8) : reflection y (X i) = X (σ i) := by
    fin_cases i <;> simp [X,σ,twoFixed,pairPoint,pairBack,ey]
  have rz (i : Fin 8) : reflection mirrorNormal (X i) = X (τ i) := by
    fin_cases i <;> simp [X,τ,twoFixed,pairPoint,pairBack,ez]
  have he : reflection y ∘ X=X ∘ σ := funext ry
  have hi : Function.Injective X := hc.1
  have hf : fixed X y = {X 2,X 3} := by
    ext p
    constructor
    · rintro ⟨⟨i,rfl⟩,e⟩
      rw [ry,hi.eq_iff] at e
      have hk : i=2 ∨ i=3 := by fin_cases i <;> first | decide | simp [σ] at e
      rcases hk with rfl|rfl <;> simp
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl)
      · exact ⟨Set.mem_range_self 2,ry 2⟩
      · exact ⟨Set.mem_range_self 3,ry 3⟩
  refine ⟨y,⟨⟨hy,?_⟩,by simp [ip,mirrorNormal,y,xyz]⟩,?_,?_⟩
  · change reflection y '' Set.range X=Set.range X
    rw [←Set.range_comp,he,Function.Surjective.range_comp hs]
  · exact hf ▸ Set.ncard_pair (hi.ne (show (2:Fin 8)≠3 by decide))
  · apply Set.disjoint_left.mpr
    rintro _ ⟨⟨i,rfl⟩,hz⟩ h
    have h' : reflection y (X i)=X i := h.2
    change reflection mirrorNormal (X i)=X i at hz
    rw [ry,hi.eq_iff] at h'
    rw [rz,hi.eq_iff] at hz
    have e : ∀ j : Fin 8, ¬(σ j=j ∧ τ j=j) := by intro j;fin_cases j <;> decide
    exact e i ⟨h',hz⟩

private lemma narrow (h₀ : M730) (h₁ : M731) (h₂ : M732) (h₃ : M733)
    (h₄ : M734) (h₅ : M402) {f : ℝ → ℝ} {c a b m h k d : ℝ}
    (hf : Spectrum f) (hr : Realizable (twoFixed c a b m h k d))
    (hw : twoNarrow c a b m h k d)
    (hc : mirrorCritical8 f (twoFixed c a b m h k d))
    (hn : ¬compareFromFive (twoFixed c a b m h k d)) :
    otherTwo (twoFixed c a b m h k d) mirrorNormal := by
  have hx : Configuration (twoFixed c a b m h k d) := hr.choose_spec.2.1
  rcases le_or_gt (maxDot (twoFixed c a b m h k d)) 0.280 with he|he
  · obtain ⟨hm,hl⟩ := low h₁ hx hw he
    obtain ⟨rfl,rfl,rfl⟩ := h₂ _ _ _ _ _ _ _ _ hf hx hl hm hc
    exact symmetrical _ _ _ _ hx
  · rcases h₀ _ _ _ _ _ _ _ hx hw he with h|h|h
    · exact (hn h).elim
    · obtain ⟨rfl,rfl,rfl⟩ := h₃ _ _ _ _ _ _ _ _ hf hx hw he h hc
      exact symmetrical _ _ _ _ hx
    · by_contra he'
      exact high h₅ h₄ hr hw h he'

end
end M735Work
open M735Work

theorem verifiedM735 (hM719 : M719) (hM727 : M727) (hM728 : M728) (hM729 : M729) (hM730 : M730) (hM731 : M731) (hM732 : M732) (hM733 : M733) (hM734 : M734) (hM402 : M402) (hM428 : M428) : M735 := by
  intro X u hr hm hn
  obtain ⟨Q,σ,hu,hs⟩ := hM727 X u hr hm hn
  let Y := fun i => Q (X (σ i))
  have eq : ∀ i, Q (X (σ i))=Y i := fun i => rfl
  obtain ⟨hr',hm',hn'⟩ := moved Q σ eq hr hm
  refine back Q σ eq ?_
  rw [hu] at hm' hn' ⊢
  by_contra hbad
  obtain ⟨f,hf,hmin⟩ := spectrum hr'
  obtain ⟨hl,hc,hno⟩ := hM719 f Y hf hmin hm' (Or.inr ⟨hn'.trans hn,hbad⟩)
  change adjacentFixed Y ∨ separatedFixed Y at hs
  rcases hs with ha|ha
  · exact hno (adjacent hM728 hM428 hmin.1 ha hl)
  · rcases hM729 Y hmin.1 ha hl with he|⟨c,a,b,m,h,k,d,he,hw⟩
    · exact hno he
    · apply hbad
      rw [he] at hr' hc hno ⊢
      exact narrow hM730 hM731 hM732 hM733 hM734 hM402 hf hr' hw hc hno

end Sphere.Proofs
