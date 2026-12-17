import SphereTasks.Part1B
import SphereTasks.Part3
import Mathlib.Tactic.Linarith

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M311Aux

abbrev I := Fin 7
abbrev Perm := Equiv.Perm I

variable {X Y : Points 7} {σ : Perm} {u : E}

lemma axial (hX : design7 X) (u : E) (hu : ‖u‖ = 1) : ∑ i, ⟪X i,u⟫^2 = 7/3 := by
  have he (x : E) : ⟪x,u⟫^2 =
      ∑ a, ∑ b, (x a * x b * (u a * u b)) := by
    rw [sq,PiLp.inner_apply,Finset.sum_mul]
    simp only [Real.inner_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have en : ∑ a, u a * u a = 1 := by
    simpa only [PiLp.inner_apply,Real.inner_apply] using
      (show ⟪u,u⟫ = 1 by rw [real_inner_self_eq_norm_sq,hu,one_pow])
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a, (u a * u a) * (7/3) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hX.2.2,ite_mul,zero_mul]
      simp [mul_comm]
    _ = 7/3 := by rw [← Finset.sum_mul,en,one_mul]

lemma cube (hX : design7 X) (hY : design7 Y) (hd : dual7 X Y) :
    cubeNorm X + cubeNorm Y = 49/9 := by
  have row (i : I) : (∑ j, dGram X j i ^3) + (∑ j, dGram Y j i ^3) = 7/9 := by
    have hx : ∑ j, dGram X j i = 0 := by
      unfold dGram
      rw [← sum_inner,hX.2.1,inner_zero_left]
    have he (j : I) : dGram X j i ^3 + dGram Y j i ^3 =
        (if j = i then 91/27 else 0) - dGram X j i ^2 - dGram X j i / 3 - 1/27 := by
      by_cases h : j = i
      · subst j
        norm_num [dGram,hX.1 i,hY.1 i]
      · rw [ite_eq_right h,hd j i h]
        ring
    rw [← Finset.sum_add_distrib]
    simp_rw [he]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_div,hx,show ∑ j, dGram X j i ^2 = 7/3 from axial hX (X i) (hX.1 i)]
    norm_num [I]
  unfold cubeNorm
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => dGram Y i j ^3),
    ← Finset.sum_add_distrib]
  simp_rw [row]
  norm_num [I]

def Sym (X : Points 7) (σ : Perm) :=
  ∀ i j, dGram X (σ i) (σ j) = dGram X i j

lemma sym (hX : design7 X) (hY : design7 Y) (hd : dual7 X Y) (σ : Perm) :
    Sym X σ ↔ Sym Y σ := by
  constructor
  · intro h i j
    by_cases e : i = j
    · subst j; simp [dGram,hY.1 i,hY.1 (σ i)]
    · rw [hd _ _ (σ.injective.ne e),hd _ _ e,h]
  · intro h i j
    by_cases e : i = j
    · subst j; simp [dGram,hX.1 i,hX.1 (σ i)]
    · have q := h i j
      rw [hd _ _ (σ.injective.ne e),hd _ _ e] at q
      linarith

lemma induce {g : E → E} (hx : Function.Injective X) (hp : Preserves X g)
    (hg : Function.Involutive g) :
    ∃ σ : Perm, Function.Involutive σ ∧ ∀ i, X (σ i) = g (X i) := by
  have pre (i : I) : ∃ j, X j = g (X i) := by
    change g (X i) ∈ Set.range X
    rw [← hp]
    exact ⟨X i,Set.mem_range_self _,rfl⟩
  choose f hf using pre
  have h : Function.Involutive f := by
    intro i
    apply hx
    rw [hf,hf,hg]
  exact ⟨h.toPerm f,h,hf⟩

lemma preserves {g : E → E} (h : ∀ i, X (σ i) = g (X i)) : Preserves X g := by
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨σ i,h i⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,Set.mem_range_self (σ.symm i),by rw [← h,σ.apply_symm_apply]⟩

lemma fixed_index (h : Function.Involutive σ) : ∃ i, σ i = i := by
  by_contra! hn
  let f (i : I) := if i < σ i then 1 else 0
  have e (i : I) : f i + f (σ i) = 1 := by
    rcases lt_or_gt_of_ne (hn i) with hi|hi <;> simp [f,h i,hi,hi.not_gt]
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp] at eq
  norm_num [I] at eq
  omega

lemma reflection_axis (hu : ‖u‖ = 1) (x : E) :
    ⟪reflection u x,u⟫ = -⟪x,u⟫ := by
  rw [reflection,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  ring

lemma reflection_inv (hu : ‖u‖ = 1) : Function.Involutive (reflection u) := by
  intro x
  rw [reflection,reflection_axis hu,reflection,mul_neg,neg_smul,sub_neg_eq_add,sub_add_cancel]

lemma half_axis (hu : ‖u‖ = 1) (x : E) : ⟪halfTurn u x,u⟫ = ⟪x,u⟫ := by
  rw [halfTurn,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  ring

lemma half_inv (hu : ‖u‖ = 1) : Function.Involutive (halfTurn u) := by
  intro x
  rw [halfTurn,half_axis hu,halfTurn,sub_sub_cancel]

lemma reflection_inner (hu : ‖u‖ = 1) (x y : E) :
    ⟪reflection u x,reflection u y⟫ = ⟪x,y⟫ := by
  simp only [reflection,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hu,real_inner_comm y u]
  ring

lemma half_inner (hu : ‖u‖ = 1) (x y : E) :
    ⟪halfTurn u x,halfTurn u y⟫ = ⟪x,y⟫ := by
  have e (z : E) : halfTurn u z = -reflection u z := by rw [reflection,halfTurn,neg_sub]
  rw [e,e,inner_neg_neg,reflection_inner hu]

def tr (X : Points 7) (σ : Perm) := ∑ i, dGram X (σ i) i

lemma residual (hX : design7 X) (σ : Perm) (g : E → E)
    (hg : ∀ x y, ⟪g x,g y⟫ = ⟪x,y⟫) :
    (∑ i, ⟪X (σ i),g (X i)⟫) ≤ 7 ∧
    ((∑ i, ⟪X (σ i),g (X i)⟫) = 7 ↔ ∀ i, X (σ i) = g (X i)) := by
  let R (i : I) := ‖X (σ i) - g (X i)‖ ^ 2
  have he (i : I) : R i = 2 - 2*⟪X (σ i),g (X i)⟫ := by
    have hh : ‖g (X i)‖ ^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,hg,real_inner_self_eq_norm_sq,hX.1 i,one_pow]
    rw [show R i = _ from norm_sub_sq_real _ _,hh,hX.1 (σ i)]
    ring
  have hp (i : I) (_ : i ∈ Finset.univ) : 0 ≤ R i := sq_nonneg _
  have eq : ∑ i, R i = 14 - 2 * ∑ i, ⟪X (σ i),g (X i)⟫ := by
    simp_rw [he]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    norm_num [I]
  constructor
  · linarith [Finset.sum_nonneg hp]
  · rw [show (∑ i, ⟪X (σ i),g (X i)⟫) = 7 ↔ ∑ i, R i = 0 by
          constructor <;> intro h <;> linarith,
        Finset.sum_eq_zero_iff_of_nonneg hp]
    simp [R,sub_eq_zero]

lemma ref_bound (hX : design7 X) (hu : ‖u‖ = 1)
    (ha : ∀ i, ⟪X (σ i),u⟫ = -⟪X i,u⟫) :
    tr X σ ≤ 7/3 ∧ (tr X σ = 7/3 ↔ ∀ i, X (σ i) = reflection u (X i)) := by
  have he (i : I) : ⟪X (σ i),reflection u (X i)⟫ = dGram X (σ i) i + 2*⟪X i,u⟫^2 := by
    rw [reflection,inner_sub_right,real_inner_smul_right,ha,dGram]
    ring
  have h := residual hX σ _ (reflection_inner hu)
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,axial hX u hu] at h
  unfold tr
  exact ⟨by linarith [h.1],by rw [← h.2]; constructor <;> intro h0 <;> linarith⟩

lemma half_bound (hX : design7 X) (hu : ‖u‖ = 1)
    (ha : ∀ i, ⟪X (σ i),u⟫ = ⟪X i,u⟫) :
    tr X σ = -7/3 ↔ ∀ i, X (σ i) = halfTurn u (X i) := by
  have he (i : I) : ⟪X (σ i),halfTurn u (X i)⟫ = 2*⟪X i,u⟫^2 - dGram X (σ i) i := by
    rw [halfTurn,inner_sub_right,real_inner_smul_right,ha,dGram]
    ring
  have h := (residual hX σ _ (half_inner hu)).2
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum,axial hX u hu] at h
  rw [← h,tr]
  constructor <;> intro heq <;> linarith

-- The constant line accounts for one fixed label. Any additional fixed label
-- strictly increases the combined trace on the two complementary frames.
lemma total (hX : design7 X) (hY : design7 Y) (hd : dual7 X Y) (p : I) (hp : σ p = p) :
    0 ≤ tr X σ + tr Y σ ∧ (tr X σ + tr Y σ = 0 ↔ ∀ i, σ i = i → i = p) := by
  let f (i : I) := (if i = p then (7:ℝ)/3 else 0) - 1/3
  let g (i : I) := dGram X (σ i) i + dGram Y (σ i) i
  have he (i : I) : g i = if σ i = i then 2 else -1/3 := by
    unfold g
    by_cases h : σ i = i
    · rw [ite_eq_left h,h]
      norm_num [dGram,hX.1 i,hY.1 i]
    · rw [ite_eq_right h,hd _ _ h]
      ring
  have hle (i : I) (_ : i ∈ Finset.univ) : f i ≤ g i := by
    rw [he]
    unfold f
    by_cases h : i = p
    · subst i; norm_num [hp]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  have hsf : ∑ i, f i = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib]
    norm_num [I]
  have hsg : ∑ i, g i = tr X σ + tr Y σ := Finset.sum_add_distrib
  rw [← hsg,← hsf]
  refine ⟨Finset.sum_le_sum hle,eq_comm.trans ((Finset.sum_eq_sum_iff_of_le hle).trans ?_)⟩
  constructor
  · intro h i hi
    by_contra hn
    have eq := h i (Finset.mem_univ _)
    rw [he,ite_eq_left hi] at eq
    norm_num [f,hn] at eq
  · intro h i _
    rw [he]
    by_cases hi : i = p
    · subst i; norm_num [f,hp]
    · norm_num [f,hi,mt (h i) hi]

lemma neg_axis (hY : design7 Y) (hx : Function.Injective X)
    (hs : Sym X σ) (hσ : Function.Involutive σ) (hne : tr Y σ ≠ 7) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ i, ⟪X (σ i),u⟫ = -⟪X i,u⟫ := by
  have hm : ∃ j, σ j ≠ j := by
    by_contra! hh
    apply hne
    unfold tr
    have eq (i : I) : dGram Y (σ i) i = 1 := by simp [hh,dGram,hY.1 i]
    simp [eq,I]
  obtain ⟨j,hj⟩ := hm
  let w := X (σ j) - X j
  have hw : w ≠ 0 := sub_ne_zero.mpr (hx.ne hj)
  refine ⟨‖w‖⁻¹ • w,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · intro i
    have e := hs i (σ j)
    rw [hσ j] at e
    simp only [w,real_inner_smul_right,inner_sub_right]
    change _ * (dGram X (σ i) (σ j) - dGram X (σ i) j) = _
    rw [hs,e]
    unfold dGram
    ring

lemma duality (hX : design7 X) (hY : design7 Y) (hd : dual7 X Y)
    (hx : Function.Injective X) (hy : Function.Injective Y) :
    oneMirror X ↔ hasHalf7 Y := by
  constructor
  · rintro ⟨u,⟨hu,hp⟩,hf⟩
    obtain ⟨σ,hσ,h⟩ := induce hx hp (reflection_inv hu)
    have hs : Sym X σ := by
      intro i j
      rw [dGram,h,h,reflection_inner hu]
      rfl
    have he := (sym hX hY hd σ).mp hs
    obtain ⟨p,hfix⟩ := fixed_index hσ
    have huq (i : I) (hi : σ i = i) : i = p := by
      obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp hf
      have e (j : I) (hj : σ j = j) : X j = z := by
        change X j ∈ ({z} : Set E)
        rw [← hz]
        exact ⟨Set.mem_range_self _,by rw [← h,hj]⟩
      exact hx ((e i hi).trans (e p hfix).symm)
    have htr := (total hX hY hd p hfix).2.mpr huq
    have hxr := (ref_bound hX hu (σ := σ) (by
      intro i
      rw [h,reflection_axis hu])).2.mpr h
    have hyh := (half_bound hY (hY.1 p) (σ := σ) (by
      intro i
      have e := he i p
      rw [hfix] at e
      exact e)).mp (by linarith)
    exact ⟨Y p,hY.1 p,preserves hyh⟩
  · rintro ⟨u,hu,hp⟩
    obtain ⟨σ,hσ,h⟩ := induce hy hp (half_inv hu)
    have hs : Sym Y σ := by
      intro i j
      rw [dGram,h,h,half_inner hu]
      rfl
    have he := (sym hX hY hd σ).mpr hs
    have hyh := (half_bound hY hu (σ := σ) (by
      intro i
      rw [h,half_axis hu])).mpr h
    obtain ⟨v,hv,ha⟩ := neg_axis hY hx he hσ (by linarith)
    obtain ⟨p,hfix⟩ := fixed_index hσ
    have htr := total hX hY hd p hfix
    have hb := ref_bound hX hv ha
    have hxr := hb.2.mp (by linarith [htr.1,hb.1])
    have huq := htr.2.mp (by linarith [htr.1,hb.1])
    refine ⟨v,⟨hv,preserves hxr⟩,Set.ncard_eq_one.mpr ⟨X p,?_⟩⟩
    ext z
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact congrArg X (huq i (hx ((hxr i).trans hi)))
    · rintro (rfl : z = X p)
      exact ⟨Set.mem_range_self _,by rw [← hxr,hfix]⟩

end M311Aux
open M311Aux

theorem verifiedM311 (hM303 : M303) (hM121 : M121) : M311 := by
  -- Ordered frame contractions supply the lower moments directly.
  clear hM121
  intro X Y hX hY hd
  exact ⟨cube hX hY hd,duality hX hY hd (hM303 X hX).1.1 (hM303 Y hY).1.1,
    sym hX hY hd⟩

end Sphere.Proofs
