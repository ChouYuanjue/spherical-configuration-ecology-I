import SphereWork.M584.Energy

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X : Points n} {ε : ℝ}

def NoCollision (f : ℝ → ℝ) (X : Points n) : Prop :=
  ∀ Y : Points n, UnitPoints Y → ¬ Function.Injective Y →
    Energy (dot f) X < Energy (dot f) Y

private def scale (ε H : ℝ) := H * Real.exp (-(H * (1-(1/3-ε))))

private lemma scaled_term (he : 0 < ε) {t : ℝ} (ht : t < 1) :
    Tendsto (fun H => scale ε H * centeredDouble ε H t) atTop (𝓝 0) := by
  let a := 1-(1/3-ε)
  have ha : 0 < a := by unfold a; linarith
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_mul_const ha)
  have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
    (tendsto_id.atTop_mul_const (sub_pos.mpr ht))
  have c := ((h₁.div_const a).mul_const (leftAtom ε t)).add h₂
  simp only [Function.comp_def,id_eq,pow_one,pow_zero,one_mul,zero_div,zero_mul,add_zero] at c
  refine c.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H h
  have eq : -(H*(1-t)) = -(H*a) + H*(t-(1/3-ε)) := by unfold a; ring
  rw [eq,Real.exp_add]
  change H*a*Real.exp (-(H*a))/a * leftAtom ε t + _ =
    H*Real.exp (-(H*a)) * (leftAtom ε t + 1/H*Real.exp (H*(t-(1/3-ε))))
  field_simp

private lemma scaled_energy (he : 0 < ε) (cx : Configuration X) :
    Tendsto (fun H => scale ε H * Energy (dot (centeredDouble ε H)) X) atTop (𝓝 0) := by
  have e : (0:ℝ) = ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (0:ℝ) := by simp
  unfold Energy dot
  simp only [Finset.mul_sum]
  rw [e]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
  have h : i < j := (Finset.mem_filter.mp hj).2
  have hn : 0 < ‖X i - X j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun a => h.ne (cx.1 a))
  have hs := sq_pos_of_pos hn
  rw [norm_sub_sq_real,cx.2 i,cx.2 j] at hs
  exact scaled_term he (by linarith)

private lemma collision_pair {Y : Points n} (h : ¬ Function.Injective Y) :
    ∃ i j, i < j ∧ Y i = Y j := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,hij⟩ := h
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,h,e⟩
  · exact ⟨j,i,h,e.symm⟩

lemma separate_collisions (he : 0 < ε) (cx : Configuration X) :
    ∀ᶠ H in atTop, NoCollision (centeredDouble ε H) X := by
  filter_upwards [(scaled_energy he cx).eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with H hx h
  have sp : 0 < scale ε H := mul_pos h (Real.exp_pos _)
  intro Y cy hy
  obtain ⟨i,j,hij,eq⟩ := collision_pair hy
  let f := centeredDouble ε H
  have nn (x y : E) : 0 ≤ dot f x y := by
    unfold dot f centeredDouble cappedPot leftAtom
    dsimp; positivity
  have low : f 1 ≤ Energy (dot f) Y := by
    have e : f 1 = dot f (Y i) (Y j) := by
      unfold dot
      rw [eq,real_inner_self_eq_norm_sq,cy,one_pow]
    rw [e]
    refine le_trans (Finset.single_le_sum
      (f := fun k => dot f (Y i) (Y k)) (fun k _ => nn _ _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hij⟩)) ?_
    exact Finset.single_le_sum (f := fun k =>
        ∑ l ∈ Finset.univ.filter (fun l => k < l), dot f (Y k) (Y l))
      (fun k _ => Finset.sum_nonneg (fun _ _ => nn _ _)) (Finset.mem_univ i)
  have big : 1 ≤ scale ε H * f 1 := by
    have non : 0 ≤ leftAtom ε 1 := by unfold leftAtom; dsimp; positivity
    have eq' : scale ε H * (1/H * Real.exp (H*(1-(1/3-ε)))) = 1 := by
      unfold scale
      rw [Real.exp_neg]
      field_simp
    unfold f centeredDouble cappedPot
    rw [mul_add,eq']
    exact le_add_of_nonneg_left (mul_nonneg sp.le non)
  exact lt_of_mul_lt_mul_left
    (lt_of_lt_of_le hx (big.trans (mul_le_mul_of_nonneg_left low sp.le))) sp.le

end Sphere.Proofs.M584Work
