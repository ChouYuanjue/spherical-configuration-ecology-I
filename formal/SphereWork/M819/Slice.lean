import SphereWork.M819.Involution
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open Filter Metric Set Topology MeasureTheory NormedSpace
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

/-! ## Smooth exponential slice at the antiprism -/

def point (x v : E) : E :=
  Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v

lemma point_zero (x : E) : point x 0 = x := by simp [point]

lemma onSlice_eq_point {n : ℕ} (X : Points n) (v : Points n) (i : Fin n) :
    onSlice X v i = point (X i) (v i) := by
  simp [onSlice, sphericalPath, point]

/-- `v ↦ (w ↦ <x,w> v - <v,w> x)` as a continuous linear map. -/
def rotateGenerator (x : E) : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun w => ⟪x,w⟫ • v - ⟪v,w⟫ • x
          map_add' := by
            intro y z
            rw [inner_add_right, inner_add_right, add_smul, add_smul]
            abel
          map_smul' := by
            intro a y
            rw [real_inner_smul_right, real_inner_smul_right, RingHom.id_apply,
              mul_smul, mul_smul, smul_sub] }
      map_add' := by
        intro v w
        ext y : 1
        change ⟪x,y⟫ • (v+w) - ⟪v+w,y⟫ • x =
          (⟪x,y⟫ • v - ⟪v,y⟫ • x) + (⟪x,y⟫ • w - ⟪w,y⟫ • x)
        rw [inner_add_left, smul_add, add_smul]
        abel
      map_smul' := by
        intro a v
        ext y : 1
        change ⟪x,y⟫ • a • v - ⟪a • v,y⟫ • x = a • (⟪x,y⟫ • v - ⟪v,y⟫ • x)
        rw [real_inner_smul_left, smul_sub, mul_smul, smul_comm ⟪x,y⟫ a] }

lemma rotate_apply (x v w : E) :
    rotateGenerator x v w = ⟪x,w⟫ • v - ⟪v,w⟫ • x := rfl

lemma rotate_at_base {x v : E} (h : ‖x‖ = 1) (h0 : ⟪x,v⟫ = 0) :
    rotateGenerator x v x = v := by
  have hz : ⟪v,x⟫ = 0 := (real_inner_comm x v).trans h0
  rw [rotate_apply, real_inner_self_eq_norm_sq, h, hz]
  norm_num

lemma exponential_formula {x v : E} (h : ‖x‖ = 1) (h0 : ⟪x,v⟫ = 0) :
    exp (rotateGenerator x v) x =
      Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v := by
  by_cases hv : v = 0
  · simp [hv, point]
  let A := rotateGenerator x v
  have nz := norm_ne_zero_iff.mpr hv
  have Ax : A x = v := rotate_at_base h h0
  have Av : A v = -(‖v‖^2) • x := by
    change rotateGenerator x v v = _
    rw [rotate_apply, real_inner_self_eq_norm_sq, h0, zero_smul, zero_sub, neg_smul]
  let p (t : ℝ) := Real.cos (t*‖v‖) • x + (Real.sin (t*‖v‖)/‖v‖) • v
  let q (t : ℝ) := exp (t • A) x
  have dp (t : ℝ) : HasDerivAt p (A (p t)) t := by
    have dt := (hasDerivAt_id' t).mul_const ‖v‖
    have g := (dt.cos.smul_const x).add ((dt.sin.div_const ‖v‖).smul_const v)
    unfold p
    rw [map_add, map_smul, map_smul, Ax, Av, smul_smul, add_comm]
    convert g using 1
    rw [one_mul, mul_div_cancel_right₀ _ nz]
    congr 2
    field_simp
  have dq (t : ℝ) : HasDerivAt q (A (q t)) t := by
    have d := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
    simpa only [q, map_zero, add_zero, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply] using d
  let f (t : ℝ) := ⟪q t - p t, q t - p t⟫
  have d0 (t : ℝ) : HasDerivAt f 0 t := by
    have d := (dq t).sub (dp t)
    rw [← map_sub] at d
    convert d.inner ℝ d using 1
    suffices ∀ y : E, 0 = ⟪y, A y⟫ + ⟪A y, y⟫ from this _
    intro y
    unfold A
    rw [rotate_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm v y, real_inner_comm x y]
    ring
  have ef := is_const_of_deriv_eq_zero (fun t => (d0 t).differentiableAt)
    (fun t => (d0 t).deriv) 1 0
  have q0 : q 0 = x := by
    have hz : (0:ℝ) • A = (0 : E →L[ℝ] E) := zero_smul ℝ A
    calc
      q 0 = exp (0 : E →L[ℝ] E) x := congrArg (fun B : E →L[ℝ] E => exp B x) hz
      _ = x := (congrArg (fun B : E →L[ℝ] E => B x)
        (exp_zero : exp (0 : E →L[ℝ] E) = 1)).trans rfl
  have p0 : p 0 = x := by simp [p]
  unfold f at ef
  rw [p0, q0, sub_self, inner_zero_left] at ef
  simpa only [q, p, A, one_smul, one_mul] using
    (sub_eq_zero.mp (inner_self_eq_zero.mp ef))

/-- The local slice parametrization at the antiprism. -/
def sliceMap (q : ℝ) (L : Vec 13 →ₗ[ℝ] Points 8) (p : Vec 13) : Points 8 :=
  onSlice (antiprism q) (L p)

lemma sliceMap_zero (q : ℝ) (L : Vec 13 →ₗ[ℝ] Points 8) :
    sliceMap q L 0 = antiprism q := by
  funext i
  simp [sliceMap, onSlice, sphericalPath]

/-- The linear map `p ↦ rotateGenerator (X i) (L p i)`. -/
def sliceGen (q : ℝ) (L : Vec 13 →ₗ[ℝ] Points 8) (i : Fin 8) :
    Vec 13 →L[ℝ] (E →L[ℝ] E) :=
  (rotateGenerator (antiprism q i)).comp
    ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap)

lemma point_norm {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x,v⟫ = 0) : ‖point x v‖ = 1 := by
  by_cases h : v = 0
  · rw [h, point_zero, hx]
  have hn := norm_ne_zero_iff.mpr h
  have hs : ‖point x v‖^2 = 1 := by
    rw [point, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hv,
      norm_smul, norm_smul, hx, mul_one, mul_zero, mul_zero, mul_zero, add_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn), add_comm]
    exact Real.sin_sq_add_cos_sq _
  nlinarith [norm_nonneg (point x v)]

lemma slice_exp (q : ℝ) (L : Vec 13 →ₗ[ℝ] Points 8) (hq0 : 0 < q) (hq1 : q < 1)
    (hL : ∀ p, normalSlice (antiprism q) (L p)) (p : Vec 13) (i : Fin 8) :
    sliceMap q L p i = exp (sliceGen q L i p) (antiprism q i) := by
  have ht := hL p
  have h0 : ⟪antiprism q i, (L p) i⟫ = 0 := ht.1 i
  have hnorm : ‖antiprism q i‖ = 1 := antiprism_unit hq0.le hq1.le i
  simpa [sliceMap, onSlice_eq_point, sliceGen, point] using
    (exponential_formula hnorm h0).symm

lemma slice_contDiff (q : ℝ) (L : Vec 13 →ₗ[ℝ] Points 8) (hq0 : 0 < q) (hq1 : q < 1)
    (hL : ∀ p, normalSlice (antiprism q) (L p)) :
    ContDiff ℝ 2 (sliceMap q L) := by
  rw [contDiff_pi]
  intro i
  have hEq : (fun p => sliceMap q L p i) =
      fun p => exp (sliceGen q L i p) (antiprism q i) := by
    funext p
    exact slice_exp q L hq0 hq1 hL p i
  rw [hEq]
  have hExp : ContDiff ℝ 2 (fun A : E →L[ℝ] E => exp A) :=
    contDiff_iff_contDiffAt.mpr fun A =>
      (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt
  have hExpEval : ContDiff ℝ 2 (fun A : E →L[ℝ] E => exp A (antiprism q i)) := by
    simpa using hExp.clm_apply contDiff_const
  exact hExpEval.comp (sliceGen q L i).contDiff

lemma sliceMap_unit (q : ℝ) (L : Vec 13 →ₗ[ℝ] Points 8) (hq0 : 0 < q) (hq1 : q < 1)
    (hL : ∀ p, normalSlice (antiprism q) (L p)) (p : Vec 13) (i : Fin 8) :
    ‖sliceMap q L p i‖ = 1 := by
  rw [sliceMap, onSlice_eq_point]
  exact point_norm (antiprism_unit hq0.le hq1.le i) ((hL p).1 i)

lemma HZ_point (x v : E) : HZ (point x v) = point (HZ x) (HZ v) := by
  simp only [point, map_add, map_smul, HZ_norm]

lemma sliceMap_Tcoord (q : ℝ) (hq0 : 0 ≤ q) (L : Vec 13 →ₗ[ℝ] Points 8)
    (T : Vec 13 →ₗ[ℝ] Vec 13) (hLT : ∀ p, L (T p) = Tvel (L p))
    (p : Vec 13) (i : Fin 8) :
    sliceMap q L (T p) i = HZ (sliceMap q L p (swapHalf i)) := by
  let X := antiprism q
  rw [sliceMap, sliceMap, onSlice_eq_point, onSlice_eq_point, hLT p, Tvel_apply,
    HZ_point, HZ_antiprism hq0 (swapHalf i), swapHalf_involutive]

/-! ## Energy invariance -/

lemma two_mul_energy_eq {n : ℕ} (K : E → E → ℝ) (hK : ∀ x y, K x y = K y x)
    (Y : Points n) :
    2 * Energy K Y = (∑ i, ∑ j, K (Y i) (Y j)) - ∑ i, K (Y i) (Y i) := by
  classical
  have hstep (i : Fin n) :
      (∑ j : Fin n, K (Y i) (Y j)) =
        (∑ j : Fin n, if j = i then K (Y i) (Y i) else 0) +
          (∑ j : Fin n, if i < j then K (Y i) (Y j) else 0) +
          (∑ j : Fin n, if j < i then K (Y i) (Y j) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · have hji : ¬ j < i := not_lt.mpr h.le
      have hne : j ≠ i := ne_of_gt h
      simp [h, hji, hne]
    · simp
    · have hij : ¬ i < j := not_lt.mpr h.le
      have hne : j ≠ i := ne_of_lt h
      simp [h, hij, hne]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if j = i then K (Y i) (Y i) else 0) =
      ∑ i, K (Y i) (Y i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hsum : (∑ i, ∑ j : Fin n, K (Y i) (Y j)) =
      (∑ i, K (Y i) (Y i)) +
        (∑ i, ∑ j : Fin n, if i < j then K (Y i) (Y j) else 0) +
        (∑ i, ∑ j : Fin n, if j < i then K (Y i) (Y j) else 0) := by
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag]
  have hA : (∑ i, ∑ j : Fin n, if i < j then K (Y i) (Y j) else 0) = Energy K Y := by
    simp [Energy, Finset.sum_filter]
  have hB : (∑ i, ∑ j : Fin n, if j < i then K (Y i) (Y j) else 0) =
      (∑ i, ∑ j : Fin n, if i < j then K (Y i) (Y j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [hK (Y i) (Y j)]
    · rfl
  rw [hsum, hB]
  simp only [hA]
  ring

lemma Energy_comp_perm (K : E → E → ℝ) (hK : ∀ x y, K x y = K y x)
    (Y : Points 8) (σ : Equiv.Perm (Fin 8)) :
    Energy K (fun i => Y (σ i)) = Energy K Y := by
  have h1 := two_mul_energy_eq K hK (fun i => Y (σ i))
  have h2 := two_mul_energy_eq K hK Y
  have hd : (∑ i, K (Y (σ i)) (Y (σ i))) = ∑ i, K (Y i) (Y i) := by
    exact Equiv.sum_comp σ (fun i => K (Y i) (Y i))
  have hdouble :
      (∑ i, ∑ j, K (Y (σ i)) (Y (σ j))) = ∑ i, ∑ j, K (Y i) (Y j) := by
    calc
      (∑ i, ∑ j, K (Y (σ i)) (Y (σ j)))
          = ∑ i, ∑ j, K (Y i) (Y (σ j)) := by
              exact Equiv.sum_comp σ (fun a => ∑ j, K (Y a) (Y (σ j)))
      _ = ∑ i, ∑ j, K (Y i) (Y j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact Equiv.sum_comp σ (fun j => K (Y i) (Y j))
  rw [hdouble, hd] at h1
  nlinarith

lemma Energy_HZ (g : ℝ → ℝ) (Y : Points 8) :
    Energy (dot g) (fun i => HZ (Y i)) = Energy (dot g) Y := by
  unfold Energy dot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [HZ_inner]

lemma Energy_Tvel (g : ℝ → ℝ) (Y : Points 8) :
    Energy (dot g) (fun i => HZ (Y (swapHalf i))) = Energy (dot g) Y := by
  let Z : Points 8 := fun i => Y (swapHalf i)
  have hZ : Z = fun i => Y (swapHalfEquiv i) := rfl
  calc
    Energy (dot g) (fun i => HZ (Y (swapHalf i)))
        = Energy (dot g) (fun i => HZ (Z i)) := rfl
    _ = Energy (dot g) Z := Energy_HZ g Z
    _ = Energy (dot g) (fun i => Y (swapHalfEquiv i)) := rfl
    _ = Energy (dot g) Y := by
        apply Energy_comp_perm
        intro x y
        exact congrArg g (real_inner_comm y x)

lemma energy_slice_even {q : ℝ} (hq0 : 0 ≤ q) (g : ℝ → ℝ)
    (L : Vec 13 →ₗ[ℝ] Points 8)
    (T : Vec 13 →ₗ[ℝ] Vec 13) (hLT : ∀ p, L (T p) = Tvel (L p))
    (p : Vec 13) :
    Energy (dot g) (sliceMap q L (T p)) = Energy (dot g) (sliceMap q L p) := by
  have hfun : sliceMap q L (T p) = fun i => HZ (sliceMap q L p (swapHalf i)) := by
    funext i
    exact sliceMap_Tcoord q hq0 L T hLT p i
  rw [hfun]
  exact Energy_Tvel g (sliceMap q L p)

end Sphere.Proofs.M819Work
