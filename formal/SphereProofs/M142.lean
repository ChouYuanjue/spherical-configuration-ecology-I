import SphereTasks.Part1B

open scoped BigOperators RealInnerProductSpace
open Sphere Sphere.Tasks
namespace Sphere.Proofs

private lemma block_coeff_facts (X Y : Points 4) (q : ℝ) (u v : Vec 4)
    (hs : separatedBlocks X Y q) (hu : baryCenter X u) (hv : baryCenter Y v) :
    (∀ i j, 0 ≤ blockCoeff X Y q u i j) ∧
    (∀ j, ∑ i, blockCoeff X Y q u i j = 1) ∧
    (∀ i, ∑ j, blockCoeff X Y q u i j * v j = u i) := by
  classical
  have hq : 0 < q := hs.1
  have hxu (z : E) : ∑ i, u i * ⟪X i,z⟫ = 0 := by
    have hh := congrArg (fun z' : E => (⟪z',z⟫ : ℝ)) hu.2.2
    simpa [sum_inner, inner_smul_left] using hh
  have hyv (z : E) : ∑ j, v j * ⟪z,Y j⟫ = 0 := by
    have hh := congrArg (fun z' : E => (⟪z,z'⟫ : ℝ)) hv.2.2
    simpa [inner_sum, inner_smul_right] using hh
  constructor
  · intro i j
    apply div_nonneg (mul_nonneg (le_of_lt (hu.1 i)) ?_) (le_of_lt hq)
    by_cases hij : i = j
    · subst j
      have hh := hs.2.1 i
      linarith
    · exact sub_nonneg.mpr (hs.2.2 i j hij).2
  constructor
  · intro j
    unfold blockCoeff
    rw [← Finset.sum_div]
    apply (div_eq_iff (ne_of_gt hq)).2
    have hh := hxu (Y j)
    have hs' := hu.2.1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs', one_mul]
    linarith
  · intro i
    unfold blockCoeff
    have hh := hyv (X i)
    have hs' := hv.2.1
    have hn : (∑ j, u i * (q - ⟪X i,Y j⟫) / q * v j) =
        (u i / q) * (q * (∑ j, v j) - ∑ j, v j * ⟪X i,Y j⟫) := by
      rw [mul_sub]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hn, hs', hh]
    field_simp
    ring

private noncomputable def frameMap (X : Points 4) (u : Vec 4) : E →ₗ[ℝ] E where
  toFun := weightedFrame X u
  map_add' x y := by
    simp only [weightedFrame, inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [weightedFrame, inner_smul_right, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_smul]
    congr 1
    funext i
    congr 1
    ring

private lemma frame_injective (X : Points 4) (u : Vec 4)
    (hX : FullRank X) (hu : ∀ i, 0 < u i) : Function.Injective (frameMap X u) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have hsum : (∑ i, u i * ⟪X i,z⟫^2) = 0 := by
    have hh := congrArg (fun y : E => (⟪y,z⟫ : ℝ)) hz
    simp only [inner_zero_left] at hh
    change (⟪weightedFrame X u z,z⟫ : ℝ) = 0 at hh
    simp only [weightedFrame, sum_inner, inner_smul_left, starRingEnd_apply,
      star_trivial, inner_zero_left] at hh
    convert hh using 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  have hi : ∀ i, ⟪X i,z⟫ = 0 := by
    intro i
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (le_of_lt (hu i)) (sq_nonneg _))).mp hsum i (Finset.mem_univ i)
    have := (mul_eq_zero.mp hh).resolve_left (ne_of_gt (hu i))
    nlinarith
  have hall : ∀ y ∈ Submodule.span ℝ (Set.range X), ⟪y,z⟫ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hi i
    | zero => simp
    | add x y hx hy ihx ihy => simp [inner_add_left, ihx, ihy]
    | smul a x hx ih => simp [inner_smul_left, ih]
  have hz' := hall z (by rw [hX]; exact Submodule.mem_top)
  exact inner_self_eq_zero.mp hz'

theorem verifiedM142 (hM141 : M141) : M142 := by
  classical
  intro X Y q u v hs hu hv
  have hf := frame_injective X u (hM141 X Y q hs).1 hu.1
  have hsurj := (LinearMap.injective_iff_surjective (f := frameMap X u)).mp hf
  choose p hp using fun i : Fin 4 => hsurj ((-q) • X i)
  have hc := block_coeff_facts X Y q u v hs hu hv
  refine ⟨p, hp, hc.1, hc.2.1, hc.2.2, ?_⟩
  intro j
  apply hf
  rw [map_sum]
  simp_rw [map_smul, hp, smul_smul]
  change (∑ i, (blockCoeff X Y q u i j * (-q)) • X i) = weightedFrame X u (Y j)
  have hcoeff (i : Fin 4) : blockCoeff X Y q u i j * (-q) = u i * ⟪X i,Y j⟫ - q * u i := by
    unfold blockCoeff
    field_simp [ne_of_gt hs.1]
    ring
  simp_rw [hcoeff, sub_smul, Finset.sum_sub_distrib]
  have hz : (∑ i, (q * u i) • X i) = 0 := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hu.2.2, smul_zero]
  rw [hz, sub_zero]
  rfl

end Sphere.Proofs
