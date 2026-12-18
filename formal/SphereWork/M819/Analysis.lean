import SphereWork.M819.Calculus
import SphereWork.M819.Involution
import SphereWork.M819.LocalCritical

noncomputable section
open Filter Metric Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

set_option maxHeartbeats 1000000

lemma inner_lt_one_of_config {n : ℕ} (X : Points n) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) : ⟪X i, X j⟫ < 1 := by
  have hi := hX.2 i
  have hj := hX.2 j
  have hne : X i ≠ X j := fun h => (ne_of_lt hij) (hX.1 h)
  have hne' : X i - X j ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < ‖X i - X j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne')
  have hsq := norm_sub_sq_real (X i) (X j)
  rw [hi, hj] at hsq
  nlinarith

/-- The diagonal second derivative of the slice energy is the second variation. -/
lemma sliceEnergy_hessian_eq_secondVar {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {L : Vec 13 →ₗ[ℝ] Points 8} (hL : ∀ p, normalSlice (antiprism q) (L p))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u : Vec 13) :
    (iteratedFDeriv ℝ 2 (sliceEnergy q L f) 0 : (Fin 2 → Vec 13) → ℝ) (fun _ => u) =
      secondVar f (antiprism q) (L u) := by
  have hcont : ContDiff ℝ 2 (sliceEnergy q L f) :=
    sliceEnergy_contDiff L hq0 hq1 hL hf
  rw [iteratedFDeriv_two_diag_eq_iteratedDeriv hcont 0 u]
  have hfun : (fun t : ℝ => sliceEnergy q L f (0 + t • u)) =
      fun t : ℝ => Energy (dot f) (sphericalPath (antiprism q) (L u) t) := by
    funext t
    simp only [zero_add, sliceEnergy]
    rw [sliceMap_line_eq_sphericalPath]
  rw [hfun]
  exact iteratedDeriv_two_spherical_energy hf.contDiffOn (antiprism_config hq0 hq1)

/-- A general first-variation formula for the energy along a differentiable path. -/
lemma hasDerivAt_energy_of_path {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1))
    {γ : ℝ → Points n} {Y V : Points n}
    (hγ0 : γ 0 = Y) (hγderiv : ∀ i, HasDerivAt (fun s => γ s i) (V i) 0)
    (hY : Configuration Y) :
    HasDerivAt (fun s => Energy (dot f) (γ s)) (firstVar f Y V) 0 := by
  have hterm : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      HasDerivAt (fun s : ℝ => f ⟪γ s i, γ s j⟫)
        (deriv f ⟪Y i, Y j⟫ * edgeD Y V i j) 0 := by
    intro i j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hinner : HasDerivAt (fun s : ℝ => ⟪γ s i, γ s j⟫) (edgeD Y V i j) 0 := by
      have h := HasDerivAt.inner ℝ (hγderiv i) (hγderiv j)
      simpa [hγ0, edgeD, add_comm] using h
    have hlt : ⟪Y i, Y j⟫ < 1 := inner_lt_one_of_config Y hY hij
    have hfd : HasDerivAt f (deriv f ⟪Y i, Y j⟫) ⟪Y i, Y j⟫ :=
      (hf.contDiffAt (isOpen_Iio.mem_nhds hlt)).differentiableAt (by norm_num) |>.hasDerivAt
    have hfd0 : HasDerivAt f (deriv f ⟪Y i, Y j⟫) ⟪γ 0 i, γ 0 j⟫ := by
      rw [hγ0]
      exact hfd
    have hcomp := hfd0.comp 0 hinner
    simpa [Function.comp_def] using hcomp
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        f ⟪γ s i, γ s j⟫)
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        deriv f ⟪Y i, Y j⟫ * edgeD Y V i j) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    exact hterm i j hj
  simpa [Energy, dot, firstVar] using hsum

private lemma fderiv_eq_zero_of_line {Φ : Vec 13 → ℝ} (hΦ : Differentiable ℝ Φ) (a : Vec 13)
    (h : ∀ w : Vec 13, deriv (fun s : ℝ => Φ (a + s • w)) 0 = 0) :
    fderiv ℝ Φ a = 0 := by
  ext w
  have hline : HasDerivAt (fun s : ℝ => a + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
  have hcomp := (hΦ (a + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hd : fderiv ℝ Φ a w = 0 := by
    have hder := hcomp.deriv
    simp only [zero_smul, add_zero, Function.comp_def] at hder
    rw [h w] at hder
    exact hder.symm
  simpa using hd

/-- Stationarity is invariant under an orthogonal change of coordinates. -/
lemma stationary_comp_isometry {n : ℕ} {g : ℝ → ℝ} {X Y : Points n} {Q : O}
    (hXY : ∀ i, X i = Q (Y i)) (hstat : Stationary g X) : Stationary g Y := by
  intro V hV
  have hQV : Tangent X (fun i => Q (V i)) := by
    intro i
    rw [hXY i, Q.inner_map_map]
    exact hV i
  have h := hstat (fun i => Q (V i)) hQV
  have hsum_eq : (∑ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          deriv g ⟪X i, X j⟫ * edgeD X (fun i => Q (V i)) i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          deriv g ⟪Y i, Y j⟫ * edgeD Y V i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : ⟪X i, X j⟫ = ⟪Y i, Y j⟫ := by
      rw [hXY i, hXY j, Q.inner_map_map]
    have h2 : edgeD X (fun i => Q (V i)) i j = edgeD Y V i j := by
      unfold edgeD
      rw [hXY i, hXY j, Q.inner_map_map, Q.inner_map_map]
    rw [h1, h2]
  unfold firstVar at h ⊢
  rw [hsum_eq] at h
  exact h

/-- If a configuration near the base configuration is represented by the slice
chart through `(Q,a)` and is stationary, then the slice energy is critical at `a`. -/
lemma sliceEnergy_fderiv_eq_zero_of_stationary {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {L : Vec 13 →ₗ[ℝ] Points 8} (hL : ∀ p, normalSlice (antiprism q) (L p))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {Q : O} {a : Vec 13} {X : Points 8}
    (hX : ∀ i, X i = Q (sliceMap q L a i)) (hXconf : Configuration X)
    (hstat : Stationary g X) :
    fderiv ℝ (sliceEnergy q L g) a = 0 := by
  let Y : Points 8 := sliceMap q L a
  have hXY : ∀ i, X i = Q (Y i) := hX
  have hYconf : Configuration Y := by
    refine ⟨fun i j hij => hXconf.1 ?_, fun i => sliceMap_unit q L hq0 hq1 hL a i⟩
    dsimp [Y] at hij
    calc X i = Q (sliceMap q L a i) := hX i
      _ = Q (sliceMap q L a j) := by rw [hij]
      _ = X j := (hX j).symm
  have hstatY : Stationary g Y := stationary_comp_isometry hXY hstat
  have hcont : ContDiff ℝ 2 (sliceEnergy q L g) :=
    sliceEnergy_contDiff L hq0 hq1 hL hg
  apply fderiv_eq_zero_of_line (hcont.differentiable (by norm_num))
  intro w
  let γ : ℝ → Points 8 := fun s => sliceMap q L (a + s • w)
  have hγ0 : γ 0 = Y := by
    simp [γ, Y]
  have hScont : ContDiff ℝ 2 (sliceMap q L) := slice_contDiff q L hq0 hq1 hL
  have hγdiff : ∀ i : Fin 8, DifferentiableAt ℝ (fun s : ℝ => γ s i) 0 := by
    intro i
    have hline : DifferentiableAt ℝ (fun s : ℝ => a + s • w) 0 := by fun_prop
    have hcomp : DifferentiableAt ℝ (fun s : ℝ => sliceMap q L (a + s • w)) 0 :=
      (hScont.differentiable (by norm_num)).differentiableAt.comp 0 hline
    exact (differentiableAt_pi.mp hcomp) i
  let V : Points 8 := fun i => deriv (fun s : ℝ => γ s i) 0
  have hγderiv : ∀ i : Fin 8, HasDerivAt (fun s : ℝ => γ s i) (V i) 0 := by
    intro i
    exact (hγdiff i).hasDerivAt
  have hVtan : Tangent Y V := by
    intro i
    have hunit : (fun s : ℝ => ⟪γ s i, γ s i⟫) = fun _ => (1 : ℝ) := by
      funext s
      have h := sliceMap_unit q L hq0 hq1 hL (a + s • w) i
      rw [real_inner_self_eq_norm_sq, h]
      norm_num
    have hderiv1 : HasDerivAt (fun s : ℝ => ⟪γ s i, γ s i⟫) (0 : ℝ) 0 := by
      rw [hunit]
      exact hasDerivAt_const 0 1
    have hderiv2 : HasDerivAt (fun s : ℝ => ⟪γ s i, γ s i⟫)
        (⟪V i, Y i⟫ + ⟪Y i, V i⟫) 0 := by
      have h := HasDerivAt.inner ℝ (hγderiv i) (hγderiv i)
      simpa [hγ0, add_comm] using h
    have heq := hderiv1.unique hderiv2
    change ⟪Y i, V i⟫ = 0
    have hcomm : ⟪Y i, V i⟫ = ⟪V i, Y i⟫ := real_inner_comm (V i) (Y i)
    rw [hcomm] at heq ⊢
    linarith
  have hpath := hasDerivAt_energy_of_path hg.contDiffOn hγ0 hγderiv hYconf
  -- derivative of sliceEnergy along the line
  have hslice_deriv : HasDerivAt (fun s : ℝ => sliceEnergy q L g (a + s • w)) 0 0 := by
    have hfun : (fun s : ℝ => Energy (dot g) (γ s)) =
        fun s : ℝ => sliceEnergy q L g (a + s • w) := by
      funext s
      simp [γ, sliceEnergy]
    have hzero : firstVar g Y V = 0 := hstatY V hVtan
    rw [hfun, hzero] at hpath
    exact hpath
  simpa using hslice_deriv.deriv

end Sphere.Proofs.M819Work
