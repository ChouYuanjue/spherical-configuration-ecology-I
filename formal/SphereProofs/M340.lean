import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M340Aux

lemma design_form {n : ℕ} (X : Points n)
    (hd : ∀ a b : Fin 3, (∑ i, X i a * X i b) = if a = b then (n : ℝ)/3 else 0)
    (u v : E) :
    ∑ i, ⟪X i,u⟫ * ⟪X i,v⟫ = (n:ℝ)/3 * ⟪u,v⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have ht (b : Fin 3) :
      ∑ i, X i a * u a * (X i b * v b) =
        (if a = b then (n:ℝ)/3 else 0) * (u a * v b) := by
    rw [← hd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp [ht,ite_mul]

lemma layer_form (hM307 : M307) (Y : Points 4) (hr : ∀ i, ‖Y i‖ = Real.sqrt 3)
    (u v : E) :
    ∑ i, ⟪Y i,u⟫ * ⟪Y i,v⟫ = 4 * (⟪center4 Y,u⟫ * ⟪center4 Y,v⟫ +
      ∑ i, ⟪axis4 Y i,u⟫ * ⟪axis4 Y i,v⟫) := by
  have h := (hM307 Y _ hr).1
  simp only [Fin.sum_univ_four,h,inner_add_left,real_inner_smul_left,Fin.sum_univ_three]
  norm_num [signs4]
  ring

lemma layers (hM307 : M307) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hx : capped8 X) (hl : normalizedFour X Y Z h) (u v : E) :
    2 * (⟪center4 Y,u⟫ * ⟪center4 Y,v⟫) +
      (∑ i, ⟪axis4 Y i,u⟫ * ⟪axis4 Y i,v⟫) +
      (∑ i, ⟪axis4 Z i,u⟫ * ⟪axis4 Z i,v⟫) = 2 * ⟪u,v⟫ := by
  obtain ⟨⟨σ,hy,hz⟩,_,hc⟩ := hl
  have hunit i : ‖Real.sqrt 3 • X i‖ = Real.sqrt 3 := by
    rw [norm_smul,hx.1.1.2,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_one]
  have hd : ∑ i, ⟪Real.sqrt 3 • X (σ i),u⟫ * ⟪Real.sqrt 3 • X (σ i),v⟫ = 8 * ⟪u,v⟫ := by
    rw [Equiv.sum_comp σ (fun i => ⟪Real.sqrt 3 • X i,u⟫ * ⟪Real.sqrt 3 • X i,v⟫)]
    have hh i : ⟪Real.sqrt 3 • X i,u⟫ * ⟪Real.sqrt 3 • X i,v⟫ =
        3 * (⟪X i,u⟫ * ⟪X i,v⟫) := by
      rw [real_inner_smul_left,real_inner_smul_left,mul_mul_mul_comm,
        Real.mul_self_sqrt (by norm_num)]
    simp_rw [hh]
    rw [← Finset.mul_sum,design_form X hx.1.2.2]
    norm_num
    ring
  rw [Fin.sum_univ_add (a := 4) (b := 4)] at hd
  simp_rw [← hy,← hz] at hd
  rw [layer_form hM307 Y (fun i => hy i ▸ hunit _) u v,
    layer_form hM307 Z (fun i => hz i ▸ hunit _) u v,hc,
    inner_neg_left,inner_neg_left] at hd
  linarith

lemma scaled_bound {X : Points 8} (hx : capped8 X) (i j : Fin 8) (h : i ≠ j) :
    ⟪Real.sqrt 3 • X i,Real.sqrt 3 • X j⟫ ≤ 1 := by
  have hb : ⟪X i,X j⟫ ≤ 1/3 := by
    rcases lt_or_gt_of_ne h with hh | hh
    · exact hx.2 i j hh
    · rw [real_inner_comm]; exact hx.2 j i hh
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,Real.mul_self_sqrt (by norm_num)]
  linarith

lemma mixed_flat (Y : Points 4) (hp : 0 < ‖center4 Y‖^2) :
    ⟪mixed4 Y,center4 Y⟫ = 0 := by
  rw [mixed4,sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_left,flat4,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,div_mul_cancel₀ _ hp.ne',beta4,real_inner_comm,
    sub_self,mul_zero]

lemma flat_inner (Y : Points 4) (v : E) (hv : ⟪center4 Y,v⟫ = 0) (i : Fin 3) :
    ⟪flat4 Y i,v⟫ = ⟪axis4 Y i,v⟫ := by
  rw [flat4,inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]

lemma mixed_inner (Y : Points 4) (v : E) (hv : ⟪center4 Y,v⟫ = 0) :
    ⟪mixed4 Y,v⟫ = ∑ i, ⟪axis4 Y i,center4 Y⟫ * ⟪axis4 Y i,v⟫ := by
  rw [mixed4,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,flat_inner Y v hv,beta4,real_inner_comm (center4 Y)]

end M340Aux

open M340Aux in
theorem verifiedM340 (hM307 : M307) (hM335 : M335) : M340 := by
  intro X Y Z h H
  obtain ⟨hx,hb,hl,_,_⟩ := H
  have ht := layers hM307 hx hl
  have hp : 0 < h := lt_of_lt_of_le (by norm_num) ((hM335 X hx).2.2 h hb)
  obtain ⟨⟨σ,hy,hz⟩,hh,hc⟩ := hl
  have hor : ∀ v : E, ⟪center4 Y,v⟫ = 0 → ⟪center4 Z,v⟫ = 0 := by
    intro v hv
    rw [hc,inner_neg_left,hv,neg_zero]
  refine ⟨?_,?_,?_⟩
  · let v := mixed4 Y - mixed4 Z
    have cv : ⟪center4 Y,v⟫ = 0 := by
      have h1 := mixed_flat Y (by rwa [hh])
      have h2 := mixed_flat Z (by rwa [hc,norm_neg,hh])
      rw [hc,inner_neg_right,neg_eq_zero] at h2
      rw [real_inner_comm]
      exact (inner_sub_left _ _ _).trans (by rw [h1,h2,sub_zero])
    have h0 : ⟪v,v⟫ = 0 := by
      change ⟪mixed4 Y - mixed4 Z,v⟫ = 0
      rw [inner_sub_left,mixed_inner Y v cv,mixed_inner Z v (hor v cv),hc]
      simp_rw [inner_neg_right,neg_mul,Finset.sum_neg_distrib]
      have hl := ht (center4 Y) v
      rw [cv] at hl
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  · intro v hv
    rw [real_inner_comm] at hv
    simp_rw [flat_inner Y v hv,flat_inner Z v (hor v hv),sq,Finset.sum_add_distrib]
    have he := ht v v
    rw [hv,real_inner_self_eq_norm_sq] at he
    linarith
  · intro i j
    have hn : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
      intro he
      have hh := congrArg Fin.val he
      simp at hh
      omega
    have ha : ⟪Y i,Z j⟫ ≤ 1 := by
      rw [hy,hz]
      exact scaled_bound hx _ _ (σ.injective.ne hn)
    simp only [hc,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      inner_neg_right,real_inner_self_eq_norm_sq,hh,real_inner_comm (center4 Y) (Z j)]
    apply le_of_eq_of_le _ (add_le_add_left ha _)
    field_simp
    ring

end Sphere.Proofs
