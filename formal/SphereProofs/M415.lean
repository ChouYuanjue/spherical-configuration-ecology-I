import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
open MeasureTheory Filter
namespace M415Work

private lemma shift1 (Z : Points 8) :
    shiftSum Z 1 = shiftSum Z 0 + moment Z 1 := by
  simp only [shiftSum,moment,Energy,dot,pow_zero,pow_one,Finset.sum_add_distrib]

private lemma shift2 (Z : Points 8) :
    shiftSum Z 2 = shiftSum Z 0 + 2 * moment Z 1 + moment Z 2 := by
  simp only [shiftSum,moment,Energy,dot,pow_zero,pow_one,add_sq,one_pow,mul_one,
    Finset.sum_add_distrib,Finset.mul_sum]

private lemma low (hM122 : M122) (hM405 : M405) {X : Points 8} (hx : Configuration X) :
    ∀ j : ℕ, j < 3 → shiftSum qEight j ≤ shiftSum X j := by
  obtain ⟨e₁,e₂⟩ := hM122 8 X hx.2
  obtain ⟨f₁,f₂⟩ := hM122 8 qEight hM405.2.1.2
  obtain ⟨hc,hf⟩ := hM405.2.2.1.1
  have fe : frameError qEight = 0 := by
    simp [frameError,hf]
  rw [hc,norm_zero] at f₁
  rw [fe] at f₂
  have le : 0 ≤ frameError X := by unfold frameError; positivity
  have he : shiftSum qEight 0 = shiftSum X 0 := by simp [shiftSum,Energy,dot]
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact he.le
  · rw [shift1,shift1,he]
    linarith [sq_nonneg ‖∑ i, X i‖]
  · rw [shift2,shift2,he]
    linarith [sq_nonneg ‖∑ i, X i‖]

private noncomputable def coeff (s : ℝ) (k : ℕ) := s^k / (k.factorial : ℝ)

private lemma coeff_pos {s : ℝ} (hs : 0 < s) (k : ℕ) : 0 < coeff s k :=
  div_pos (pow_pos hs _) (Nat.cast_pos.mpr (Nat.factorial_pos _))

private lemma series (s : ℝ) (X : Points 8) :
    HasSum (fun k => coeff s k * shiftSum X k) (Real.exp s * Energy (dot (expPot s)) X) := by
  simp only [shiftSum,Energy,dot,Finset.mul_sum]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  unfold expPot
  rw [← Real.exp_add,show s+s*⟪X i,X j⟫ = s*(1+⟪X i,X j⟫) by ring,Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun k => ?_
  unfold coeff
  rw [mul_pow]
  ring

/-- The middle fourteen coefficients are not individually nonnegative.
    Their weighted sum has the sign of the common comparison polynomial. -/
private lemma middle (hM412 : M412) (hM413 : M413) {X : Points 8} (hx : Configuration X)
    {k : Fin 3} (hk : missesFront X k) {s : ℝ} (hs : 0 < s) :
    0 ≤ ∑ j ∈ Finset.range 14, coeff s (3+j) * (shiftSum X (3+j)-shiftSum qEight (3+j)) := by
  let t : ℝ := 1.53*s
  have ht : 0 < t := by unfold t; positivity
  have h := mul_nonneg (show 0 ≤ t^3/100000 by positivity) (hM413 k t ht.le)
  rw [Finset.mul_sum] at h
  rw [← Fin.sum_univ_eq_sum_range]
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Nat.add_comm 3 i.val]
  have hb := hM412 X hx k hk i
  have hq : 0 < (1.53 : ℝ)^(i.val+3) := by positivity
  have hle := mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mp hb) (coeff_pos hs (i.val+3)).le
  refine le_trans ?_ hle
  unfold coeff t
  rw [pow_add,pow_add,mul_pow,mul_pow]
  exact le_of_eq (by ring)

private lemma single (hM412 : M412) (hM413 : M413) (hM414 : M414)
    (hM122 : M122) (hM405 : M405) {X : Points 8} (hx : Configuration X)
    (hbad : ∃ k, missesFront X k) (s : ℝ) (hs : 0 < s) :
    Energy (dot (expPot s)) qEight < Energy (dot (expPot s)) X := by
  obtain ⟨k,hk⟩ := hbad
  let D := fun j => coeff s j * (shiftSum X j - shiftSum qEight j)
  have hexp : HasSum D (Real.exp s * Energy (dot (expPot s)) X -
      Real.exp s * Energy (dot (expPot s)) qEight) := by
    simpa only [D,mul_sub] using (series s X).sub (series s qEight)
  have first : 0 ≤ ∑ j ∈ Finset.range 3, D j := by
    exact Finset.sum_nonneg fun j hj => mul_nonneg (coeff_pos hs j).le
      (sub_nonneg.mpr (low hM122 hM405 hx j (Finset.mem_range.mp hj)))
  have tail (j : ℕ) (hj : 17 ≤ j) : 0 < D j :=
    mul_pos (coeff_pos hs j) (sub_pos.mpr (hM414 X hx k hk j hj))
  have hmid : 0 ≤ ∑ j ∈ Finset.range 14, D (3+j) := middle hM412 hM413 hx hk hs
  have hpos : 0 < ∑ j ∈ Finset.range 18, D j := by
    rw [Finset.sum_range_succ,show (17:ℕ) = 3+14 by rfl,Finset.sum_range_add]
    exact add_pos_of_nonneg_of_pos (add_nonneg first hmid) (tail _ le_rfl)
  have bound := sum_le_hasSum (Finset.range 18) (fun j hj =>
    (tail j (by rw [Finset.mem_range] at hj; omega)).le) hexp
  exact lt_of_mul_lt_mul_left (sub_pos.mp (hpos.trans_le bound)) (Real.exp_pos s).le

/-- Interchange the integral with exactly the 28 off-diagonal summands. -/
private lemma energy_integral {μ : Measure ℝ} (hμ : PosMeasure μ)
    {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t : ℝ, t < 1 → f t = c + Laplace μ t)
    {X : Points 8} (hx : Configuration X) :
    Integrable (fun s => Energy (dot (expPot s)) X) μ ∧
    Energy (dot f) X = (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c) +
      ∫ s, Energy (dot (expPot s)) X ∂μ := by
  have lt (i j : Fin 8) (hij : i < j) : ⟪X i,X j⟫ < 1 := by
    have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr (hx.1.ne hij.ne))
    rw [norm_sub_sq_real,hx.2 i,hx.2 j] at hp
    linarith
  have edge (i j : Fin 8) (h : j ∈ Finset.univ.filter (fun j => i < j)) :
      Integrable (fun s => expPot s ⟪X i,X j⟫) μ :=
    hμ.2.2 _ (lt i j (Finset.mem_filter.mp h).2)
  have row (i : Fin 8) : Integrable (fun s =>
      ∑ j ∈ Finset.univ.filter (fun j => i < j), expPot s ⟪X i,X j⟫) μ :=
    integrable_finsetSum _ (edge i)
  refine ⟨integrable_finsetSum _ (fun i _ => row i),?_⟩
  unfold Energy dot
  rw [integral_finsetSum _ (fun i _ => row i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (edge i), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j h => hf _ (lt i j (Finset.mem_filter.mp h).2)

/-- The measure may be infinite; integrability is proved before comparison. -/
private lemma spectral (hM201 : M201) {X : Points 8} (hr : Realizable X)
    (hy : Configuration qEight)
    (he : ∀ s, 0 < s → Energy (dot (expPot s)) qEight < Energy (dot (expPot s)) X) :
    False := by
  obtain ⟨V,hV,hmin⟩ := hr
  let f : ℝ → ℝ := fun t => V (2-2*t)
  have hs : Spectrum f := ⟨V,hV,0,fun _ _ => (add_zero _).symm⟩
  obtain ⟨μ,c,hμ,hf⟩ := (hM201 f).mp hs
  obtain ⟨ix,ex⟩ := energy_integral hμ hf hmin.1
  obtain ⟨iy,ey⟩ := energy_integral hμ hf hy
  let D := fun s => Energy (dot (expPot s)) X - Energy (dot (expPot s)) qEight
  have ht : ∀ᵐ s ∂μ, 0 < s := by
    rw [ae_iff]
    simp only [not_lt]
    exact hμ.2.1
  have hp : ∀ᵐ s ∂μ, 0 < D s := ht.mono fun s h => sub_pos.mpr (he s h)
  have hn : 0 ≤ᵐ[μ] D := hp.mono fun _ h => h.le
  have hpos : 0 < ∫ s, D s ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro eq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn (ix.sub iy)).mp eq.symm
    have := ae_neBot.mpr hμ.1
    obtain ⟨s,h₁,h₂⟩ := (hp.and hz).exists
    exact h₁.ne' h₂
  unfold D at hpos
  rw [integral_sub ix iy] at hpos
  have eq (Z : Points 8) (hz : Configuration Z) : Energy (dot f) Z = Energy (chord V) Z := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold dot f chord
    rw [norm_sub_sq_real, hz.2 i, hz.2 j]
    congr 1
    ring
  rw [eq X hmin.1] at ex
  rw [eq _ hy] at ey
  have le := hmin.2 _ hy
  rw [ex,ey,add_le_add_iff_left] at le
  exact (sub_pos.mp hpos).not_ge le

end M415Work

theorem verifiedM415 (hM412 : M412) (hM413 : M413) (hM414 : M414) (hM201 : M201) (hM122 : M122) (hM405 : M405) : M415 := by
  have one := @M415Work.single hM412 hM413 hM414 hM122 hM405
  refine ⟨fun X hx => one hx,?_⟩
  intro X hr
  have hx : Configuration X := by obtain ⟨V,_,hm⟩ := hr; exact hm.1
  have bound (k : Fin 3) : meanBelow X (k.val+1) (frontLimit k) := by
    by_contra bad
    exact M415Work.spectral hM201 hr hM405.2.1 (one hx ⟨k,bad⟩)
  refine ⟨?_,bound 1,bound 2⟩
  intro i j hij
  have h := bound 0 {(i,j)} rfl (by simpa using hij)
  simpa [frontLimit,dGram] using h

end Sphere.Proofs
