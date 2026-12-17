import SphereWork.M437.Polar
import SphereWork.M437.Hermite

noncomputable section
namespace Sphere.Proofs.M437Finite
open Sphere.Tasks Sphere.Proofs.M437Cycle Sphere.Proofs.M437Polar Sphere.Proofs.M437Hermite
open scoped BigOperators RealInnerProductSpace

private lemma low_adjacent {X : Points 8} (P : Polar X) (i : Fin 6) :
    gapBase (P.height i^2) (P.height (step i)^2) (P.gap i) -
      Real.sqrt (P.height i^2*P.height (step i)^2) ≤
        ⟪X (P.C.site i), X (P.C.site (step i))⟫ := by
  have hi : P.height i^2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (P.height_bound i) 2
  rw [P.adjacent, gapBase, Real.sqrt_mul (sub_nonneg.mpr hi), ← mul_pow,
    Real.sqrt_sq_eq_abs]
  linarith only [neg_abs_le (P.height i*P.height (step i))]

private lemma B_height (k : ℕ) (z : ℝ) :
    remM k (Real.sqrt (z^2)) + remM k (-Real.sqrt (z^2)) = remM k z + remM k (-z) := by
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_neg,add_comm]

lemma remainder_lt (hM435 : M435) (hM427 : M427)
    (X : Points 8) (hX : Configuration X) (P : Polar X) (j : Fin 16) :
    remSum8 (j.val+4) (-39/50) (13/50) < Energy (dot (remM (j.val+4))) X := by
  let k := j.val+4
  have hk : 4 ≤ k := by dsimp [k]; omega
  have hk' : k ≤ 19 := by have h := j.isLt; dsimp [k]; omega
  let q : Fin 6 → ℝ := fun i => P.height i^2
  have hq (i : Fin 6) : q i ∈ Set.Icc 0 1 := by
    refine ⟨sq_nonneg _,?_⟩
    simpa [q,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (P.height_bound i) 2
  let B : Fin 6 → ℝ := fun i => remM k (P.height i) + remM k (-P.height i)
  let N : Fin 6 → ℝ := fun i => remM k ⟪X (P.C.site i), X (P.C.site (step i))⟫
  let y : Fin 6 → ℝ := fun i => (B i+B (step i))/2 + N i
  let D := remSum8 k (-39/50) (13/50)
  have hrow (i : Fin 6) :
      (D-remM k (-1))/6 < y i + antiSlope j/1000*(P.gap i-1/3) := by
    have h := hM435 j (q i) (q (step i)) (P.gap i) (hq i) (hq (step i)) (P.gap_nonneg i)
    change (D-remM k (-1))/6 <
      ((remM k (Real.sqrt (P.height i^2)) + remM k (-Real.sqrt (P.height i^2))) +
        (remM k (Real.sqrt (P.height (step i)^2)) + remM k (-Real.sqrt (P.height (step i)^2))))/2 +
        remM k (max (13/50) (gapBase (q i) (q (step i)) (P.gap i)-Real.sqrt (q i*q (step i)))) +
        antiSlope j/1000*(P.gap i-1/3) at h
    rw [B_height,B_height] at h
    have he := R_edge_bound k hk hk' (gapBase (q i) (q (step i)) (P.gap i) -
      Real.sqrt (q i*q (step i))) ⟪X (P.C.site i), X (P.C.site (step i))⟫
      (I_bound X hX (P.C.site i, P.C.site (step i))).1 (low_adjacent P i)
    change _ ≤ N i at he
    dsimp [y,B]
    linarith
  have hf := hM427.2.2 6 P.gap y (antiSlope j/1000) D (remM k (-1))
    (by decide) P.gap_sum (fun i => by norm_num; exact hrow i)
  have hs : (∑ i : Fin 6, (B i+B (step i))/2) = ∑ i, B i := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp step B]
    ring
  have hy : (∑ i, y i) = (∑ i, B i) + ∑ i, N i := by
    unfold y
    rw [Finset.sum_add_distrib,hs]
  have hg := all_cycle_edges P.C (remM k) X (fun e => R_nonneg k hk hk' _ (I_bound X hX e).1)
  rw [polar_inner hX P] at hg
  have hp : (∑ i, (remM k ⟪X (P.C.site i), X P.C.north⟫ + remM k ⟪X (P.C.site i), X P.C.south⟫)) = (∑ i, B i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [P.north_inner,south_inner]
  rw [hp] at hg
  change remM k (-1) + ((∑ i, B i) + ∑ i, N i) ≤ _ at hg
  rw [hy] at hf
  exact hf.trans_le hg

private def constEdges (k : ℕ) : ℝ :=
  ∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c0 k

private lemma split_energy (X : Points 8) (k : ℕ) :
    (3/4:ℝ)^k * shiftSum X k =
      Energy (dot (remM k)) X + constEdges k +
        c1 k*moment X 1 + c2 k*moment X 2 + c3 k*moment X 3 := by
  simp only [shiftSum, moment, Energy, dot, constEdges, Finset.mul_sum, ← mul_pow,
    split_power, pow_one, Finset.sum_add_distrib]
  ring

lemma finite_lt (hM435 : M435) (hM427 : M427) (X : Points 8)
    (hX : Configuration X) (P : Polar X)
    (hm1 : moment qEight 1 ≤ moment X 1) (hm2 : moment qEight 2 ≤ moment X 2)
    (hm3 : moment qEight 3 ≤ moment X 3)
    (k : ℕ) (hk : 4 ≤ k) (hk' : k < 20) : shiftSum qEight k < shiftSum X k := by
  let j : Fin 16 := ⟨k-4,by omega⟩
  have hj : j.val+4 = k := by dsimp [j]; omega
  have hr := remainder_lt hM435 hM427 X hX P j
  simp only [hj,remSum8,remM] at hr
  change Energy (dot (remM k)) qEight < Energy (dot (remM k)) X at hr
  obtain ⟨hc1,hc2,hc3⟩ := coeff_nonneg k hk (by omega)
  have h1 := mul_le_mul_of_nonneg_left hm1 hc1
  have h2 := mul_le_mul_of_nonneg_left hm2 hc2
  have h3 := mul_le_mul_of_nonneg_left hm3 hc3
  have H : (3/4:ℝ)^k * shiftSum qEight k < (3/4:ℝ)^k * shiftSum X k := by
    rw [split_energy qEight k, split_energy X k]
    linarith
  by_contra! h
  exact (not_le.mpr H) (mul_le_mul_of_nonneg_left h (by positivity))

end Sphere.Proofs.M437Finite
