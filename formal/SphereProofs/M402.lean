import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

noncomputable section
open scoped RealInnerProductSpace BigOperators ContDiff Topology
open MeasureTheory Filter
open Classical
namespace Sphere.Proofs
open Sphere.Tasks

private lemma contDiffOn_chord {V : ℝ → ℝ} (hV : Admissible V) :
    ContDiffOn ℝ 2 (fun t : ℝ => V (2 - 2*t)) (Set.Iio 1) := by
  have hV2 : ContDiffOn ℝ 2 V (Set.Ioi (0:ℝ)) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl]
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    constructor
    · intro x hx
      exact (hV.2 0 x hx).1.differentiableWithinAt
    constructor
    · intro h
      simp at h
    · rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi (0:ℝ))]
      constructor
      · intro x hx
        have hd : DifferentiableAt ℝ (deriv V) x := by
          simpa [iteratedDeriv_one] using (hV.2 1 x hx).1
        exact hd.differentiableWithinAt
      · intro x hx
        have hd2 : DifferentiableAt ℝ (deriv (deriv V)) x := by
          have h2 := (hV.2 2 x hx).1
          simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2
        have hcont : ContinuousAt (deriv (deriv V)) x := hd2.continuousAt
        have hcongr : derivWithin (deriv V) (Set.Ioi (0:ℝ)) =ᶠ[𝓝[Set.Ioi (0:ℝ)] x] deriv (deriv V) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact derivWithin_of_isOpen isOpen_Ioi hy
        exact hcont.continuousWithinAt.congr_of_eventuallyEq hcongr (derivWithin_of_isOpen isOpen_Ioi hx)
  have hphi : ContDiffOn ℝ 2 (fun t : ℝ => 2 - 2*t) (Set.Iio 1) := by fun_prop
  have hmap : Set.MapsTo (fun t : ℝ => 2 - 2*t) (Set.Iio 1) (Set.Ioi (0:ℝ)) := by
    intro t ht
    change 0 < 2 - 2*t
    have ht' : t < 1 := ht
    linarith [ht']
  exact hV2.comp hphi hmap

private lemma energy_dot_chord_eq {n : ℕ} (Z : Points n) (hZ : Configuration Z) (V : ℝ → ℝ) :
    Energy (dot (fun t => V (2 - 2*t))) Z = Energy (chord V) Z := by
  unfold Energy dot chord
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsq : ‖Z i - Z j‖ ^ 2 = 2 - 2 * ⟪Z i, Z j⟫ := by
    rw [norm_sub_sq_real, hZ.2 i, hZ.2 j]
    ring
  rw [hsq]

private lemma inner_mem_Ico {n : ℕ} {Z : Points n} (hZ : Configuration Z) {i j : Fin n}
    (hij : i < j) : ⟪Z i, Z j⟫ ∈ Set.Ico (-1:ℝ) 1 := by
  have hle : |⟪Z i, Z j⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (Z i) (Z j)
    simpa [hZ.2 i, hZ.2 j] using h
  constructor
  · linarith [neg_abs_le (⟪Z i, Z j⟫)]
  · have hne : Z i ≠ Z j := hZ.1.ne (ne_of_lt hij)
    have hpos : 0 < ‖Z i - Z j‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have hsq : ‖Z i - Z j‖ ^ 2 = 2 - 2 * ⟪Z i, Z j⟫ := by
      rw [norm_sub_sq_real, hZ.2 i, hZ.2 j]
      ring
    linarith

private lemma shiftSum_zero {n : ℕ} (Z : Points n) :
    shiftSum Z 0 = ∑ i : Fin n, ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℝ) := by
  simp [shiftSum, Energy, dot]

private lemma shiftSum_zero_eq {n : ℕ} (X Y : Points n) :
    shiftSum X 0 = shiftSum Y 0 := by
  rw [shiftSum_zero X, shiftSum_zero Y]

theorem verifiedM402 (hM401 : M401) (hM126 : M126) : M402 := by
  intro n m X v Y w hX hTan hYw hnonneg hpos
  rintro ⟨V, hVadm, hXmin⟩
  let f : ℝ → ℝ := fun t => V (2 - 2*t)
  have hspec : Spectrum f := ⟨V, hVadm, 0, fun t _ => by simp [f]⟩
  obtain ⟨c, hcpos, hseries⟩ := hM401 f hspec
  have hcd : ContDiffOn ℝ 2 f (Set.Iio 1) := by
    simpa [f] using contDiffOn_chord hVadm
  have hmin : Minimum (dot f) X := by
    refine ⟨hX, ?_⟩
    intro Z hZ
    have eX : Energy (dot f) X = Energy (chord V) X := by
      simpa [f] using energy_dot_chord_eq X hX V
    have eZ : Energy (dot f) Z = Energy (chord V) Z := by
      simpa [f] using energy_dot_chord_eq Z hZ V
    rw [eX, eZ]
    exact hXmin.2 Z hZ
  have hfirstzero : firstVar f X v = 0 := (hM126 n f X hcd hmin).1 v hTan
  let r : ℕ → ℝ := fun k => ((k : ℝ) + 1) * c (k + 1)
  have hedgeDer (i j : Fin n) (hij : i < j) :
      HasSum (fun k : ℕ => r k * ((1 + dGram X i j)^k * edgeD X v i j))
        (deriv f (dGram X i j) * edgeD X v i j) := by
    have ht := inner_mem_Ico hX hij
    have hs := (hseries (dGram X i j) ht).2
    have hm := hs.mul_right (edgeD X v i j)
    refine hm.congr_fun fun k => ?_
    dsimp [r]
    ring
  have hFirst : HasSum (fun k : ℕ => r k * edgePowerD X v k) (firstVar f X v) := by
    have hinner (i : Fin n) :
        HasSum (fun k : ℕ => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            r k * ((1 + dGram X i j)^k * edgeD X v i j))
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            deriv f (dGram X i j) * edgeD X v i j) := by
      apply hasSum_sum
      intro j hj
      rw [Finset.mem_filter] at hj
      exact hedgeDer i j hj.2
    have houter := hasSum_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun i k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            r k * ((1 + dGram X i j)^k * edgeD X v i j))
      (a := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            deriv f (dGram X i j) * edgeD X v i j)
      (fun i _ => hinner i)
    refine houter.congr_fun fun k => ?_
    simp only [edgePowerD, Finset.mul_sum]
  have hEnergySeries (Z : Points n) (hZ : Configuration Z) :
      HasSum (fun k : ℕ => c (k+1) * shiftSum Z (k+1))
        (Energy (dot f) Z - c 0 * shiftSum Z 0) := by
    have hedge (i j : Fin n) (hij : i < j) :
        HasSum (fun k : ℕ => c k * (1 + dGram Z i j)^k) (f (dGram Z i j)) := by
      have ht := inner_mem_Ico hZ hij
      exact (hseries (dGram Z i j) ht).1
    have hinner (i : Fin n) :
        HasSum (fun k : ℕ => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            c k * (1 + dGram Z i j)^k)
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f (dGram Z i j)) := by
      apply hasSum_sum
      intro j hj
      rw [Finset.mem_filter] at hj
      exact hedge i j hj.2
    have houter := hasSum_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun i k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            c k * (1 + dGram Z i j)^k)
      (a := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f (dGram Z i j))
      (fun i _ => hinner i)
    have h0 : HasSum (fun k : ℕ => c k * shiftSum Z k) (Energy (dot f) Z) := by
      have hRHS : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            f (dGram Z i j)) = Energy (dot f) Z := by
        simp [Energy, dot, dGram]
      rw [hRHS] at houter
      refine houter.congr_fun fun k => ?_
      simp only [shiftSum, Energy, dot, dGram, Finset.mul_sum]
    have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ => c k * shiftSum Z k) (k := 1)).mpr h0
    simpa [Finset.sum_range_one] using hshift
  have hDiff (i : Fin m) :
      HasSum (fun k : ℕ => c (k+1) * (shiftSum X (k+1) - shiftSum (Y i) (k+1)))
        (Energy (dot f) X - Energy (dot f) (Y i)) := by
    have hsub := (hEnergySeries X hX).sub (hEnergySeries (Y i) (hYw i).1)
    have h0eq : shiftSum X 0 = shiftSum (Y i) 0 := shiftSum_zero_eq X (Y i)
    have hRHS : (Energy (dot f) X - c 0 * shiftSum X 0) -
        (Energy (dot f) (Y i) - c 0 * shiftSum (Y i) 0) =
        Energy (dot f) X - Energy (dot f) (Y i) := by
      rw [h0eq]; ring
    rw [hRHS] at hsub
    refine hsub.congr_fun fun k => ?_
    ring
  have hComp : HasSum (fun k : ℕ => ∑ i : Fin m,
        w i * (c (k+1) * (shiftSum X (k+1) - shiftSum (Y i) (k+1))))
      (∑ i : Fin m, w i * (Energy (dot f) X - Energy (dot f) (Y i))) := by
    apply hasSum_sum
    intro i _
    exact (hDiff i).mul_left (w i)
  have hTotal := hFirst.add hComp
  have hTotal' : HasSum (fun k : ℕ => r k * combinedTest X v Y w k)
      (firstVar f X v + ∑ i : Fin m, w i * (Energy (dot f) X - Energy (dot f) (Y i))) := by
    refine hTotal.congr_fun fun k => ?_
    dsimp [r, combinedTest]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hk]
  have hRHSle : firstVar f X v + ∑ i : Fin m, w i * (Energy (dot f) X - Energy (dot f) (Y i)) ≤ 0 := by
    rw [hfirstzero, zero_add]
    apply Finset.sum_nonpos
    intro i _
    have hdiff : Energy (dot f) X - Energy (dot f) (Y i) ≤ 0 := by
      have h := hmin.2 (Y i) (hYw i).1
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (hYw i).2 hdiff
  have hcoefpos : ∀ k : ℕ, 0 < r k := by
    intro k
    dsimp [r]
    have h1 : (0:ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : 0 < c (k + 1) := hcpos (k + 1) (Nat.succ_pos k)
    exact mul_pos h1 h2
  have hnn : ∀ k : ℕ, 0 ≤ r k * combinedTest X v Y w k :=
    fun k => mul_nonneg (hcoefpos k).le (hnonneg k)
  obtain ⟨k0, hk0⟩ := hpos
  have hposTerm : 0 < r k0 * combinedTest X v Y w k0 := mul_pos (hcoefpos k0) hk0
  have hle : r k0 * combinedTest X v Y w k0 ≤
      firstVar f X v + ∑ i : Fin m, w i * (Energy (dot f) X - Energy (dot f) (Y i)) := by
    have h := sum_le_hasSum (s := {k0})
      (f := fun k : ℕ => r k * combinedTest X v Y w k)
      (a := firstVar f X v + ∑ i : Fin m, w i * (Energy (dot f) X - Energy (dot f) (Y i)))
      (fun k hk => hnn k) hTotal'
    simpa using h
  linarith

end Sphere.Proofs
