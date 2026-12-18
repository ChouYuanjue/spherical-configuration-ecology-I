/- Compactness on the closed unit configuration space, adapting the product
   description in SphereWork/M506/Compact.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, and SphereProofs/M203.lean
   by @ChouYuanjue (PR #624), 153f82e21820a962d031f0a10b03593914427b90,
   CC BY-NC 4.0. -/
import SphereWork.M584.Collision
import SphereWork.M584.Tube

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {f g : ℝ → ℝ} {X : Points 8}

lemma unit_compact (n : ℕ) : IsCompact {Z : Points n | UnitPoints Z} := by
  simpa only [UnitPoints,mem_sphere_zero_iff_norm] using
    (isCompact_pi_infinite (s := fun _ : Fin n => Metric.sphere (0 : E) 1)
      (fun _ => isCompact_sphere _ _))

lemma distinct_near {X : Points n} (c : Configuration X) :
    ∀ᶠ Y in 𝓝 X, Function.Injective Y := by
  have h : ∀ᶠ Y in 𝓝 X, ∀ i j, i ≠ j → Y i ≠ Y j := by
    simp only [eventually_all]
    intro i j hij
    have a : Continuous (fun Y : Points n => Y i - Y j) :=
      (continuous_apply i).sub (continuous_apply j)
    have b : X i - X j ≠ 0 := sub_ne_zero.mpr (c.1.ne hij)
    filter_upwards [a.continuousAt.eventually_ne b] with Y hY using sub_ne_zero.mp hY
  filter_upwards [h] with Y hY using fun i j e => by_contra fun h' => hY i j h' e


private def gap (f g : ℝ → ℝ) (X : Points 8) (p : ℝ × Points 8) :=
  Energy (dot (adjusted f g 0 p.1)) p.2 - Energy (dot (adjusted f g 0 p.1)) X

private def near (X : Points 8) (d : ℝ) (Y : Points 8) :=
  Function.Injective Y ∧ dist (shape X) (shape Y) < d

set_option maxHeartbeats 600000 in
private lemma local_test (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (cx : centeredRegular f X) (col : NoCollision f X) {d : ℝ} (hd : 0 < d)
    (Y : Points 8) (cy : UnitPoints Y) :
    ∀ᶠ p : ℝ × Points 8 in 𝓝 (0,Y), 0 < p.1 →
      p.1 * gap f g X p + ‖∑ i, p.2 i‖^2 / 2 ≤ 0 → near X d p.2 := by
  have c := (joint_energy (n := 8) hf hg 0).continuous
  have w : Continuous (fun p : ℝ × Points 8 => (p.1,X)) := continuous_fst.prodMk continuous_const
  have c₂ := c.comp w
  simp only [Function.comp_def] at c₂
  have cg : Continuous (gap f g X) := c.sub c₂
  by_cases sy : Centered Y
  · by_cases h : near X d Y
    · have cl : Continuous (fun Z : Points 8 => dist (shape X) (shape Z)) :=
        continuous_const.dist shape_lipschitz.continuous
      have hi : ∀ᶠ Z in 𝓝 Y, near X d Z :=
        (distinct_near ⟨h.1,cy⟩).and ((cl.tendsto Y).eventually (gt_mem_nhds h.2))
      filter_upwards [(continuous_snd.tendsto ((0:ℝ),Y)).eventually hi] with p hp
      exact fun _ _ => hp
    have pos : 0 < gap f g X (0,Y) := by
      have a : adjusted f g 0 0 = f := by rw [adjusted_zero]; funext t; simp [addLine]
      unfold gap
      simp only [a]
      apply sub_pos.mpr
      by_cases inj : Function.Injective Y
      · obtain ⟨le,e⟩ := cx.2.2.1 Y ⟨inj,cy⟩ sy
        apply lt_of_le_of_ne le
        intro eq
        exact h ⟨inj,by rw [e eq,dist_self]; exact hd⟩
      exact col Y cy inj
    have ev : ∀ᶠ p in 𝓝 ((0:ℝ),Y), 0 < gap f g X p :=
      (cg.tendsto (0,Y)).eventually (lt_mem_nhds pos)
    filter_upwards [ev] with p hp
    intro ph le
    exact (not_lt_of_ge le (add_pos_of_pos_of_nonneg (mul_pos ph hp)
      (div_nonneg (sq_nonneg _) (by norm_num)))).elim
  · have c' : Continuous (fun p : ℝ × Points 8 =>
        p.1 * gap f g X p + ‖∑ i, p.2 i‖^2 / 2) :=
      (continuous_fst.mul cg).add (by fun_prop)
    have pos : 0 < (0:ℝ) * gap f g X (0,Y) + ‖∑ i, Y i‖^2 / 2 := by
      rw [zero_mul,zero_add]
      exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr sy)) (by norm_num)
    have ev : ∀ᶠ p : ℝ × Points 8 in 𝓝 (0,Y),
        0 < p.1 * gap f g X p + ‖∑ i, p.2 i‖^2 / 2 :=
      (c'.tendsto (0,Y)).eventually (lt_mem_nhds pos)
    filter_upwards [ev] with p hp using fun _ le => (not_lt_of_ge le hp).elim

/-- Every point of the closed unit space that beats the centred reference
is a genuine configuration in the chosen shape neighbourhood. -/
lemma localize (h122 : M122) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (eg : ∀ t : ℝ, Real.exp t - (1+t) = t^2 * g t)
    (cx : centeredRegular f X) (col : NoCollision f X) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ B in atTop, ∀ Y : Points 8, UnitPoints Y →
      Energy (dot (third f B)) Y ≤ Energy (dot (third f B)) X →
        Configuration Y ∧ dist (shape X) (shape Y) < d := by
  let R (h : ℝ) (Y : Points 8) := 0 < h →
    h * gap f g X (h,Y) + ‖∑ i, Y i‖^2 / 2 ≤ 0 → near X d Y
  have ev : ∀ᶠ h in 𝓝 (0:ℝ), ∀ Y ∈ {Z : Points 8 | UnitPoints Z}, R h Y :=
    tube (unit_compact 8) (R := R) (local_test hf hg cx col hd)
  filter_upwards [tendsto_inv_atTop_zero.eventually ev,eventually_gt_atTop (0:ℝ)]
    with B hb b
  intro Y cy le
  have hle := sub_nonpos.mpr le
  rw [energy_gap h122 eg b 0 cx.1.2 cy cx.2.1] at hle
  have small : B⁻¹ * gap f g X (B⁻¹,Y) + ‖∑ i, Y i‖^2 / 2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ b
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ b.ne',one_mul]
    rw [sub_zero,mul_div_assoc] at hle
    exact hle
  have hy := hb Y cy (inv_pos.mpr b) small
  exact ⟨⟨hy.1,cy⟩,hy.2⟩

end Sphere.Proofs.M584Work
