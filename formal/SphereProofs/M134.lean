import SphereTasks.Part1B
import SphereTasks.Part2
import SphereAudit
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace M134Proof

variable {n : ℕ} {X : Points n} {f : ℝ → ℝ}

private lemma sym (X : Points n) (i j : Fin n) : vGram X i j = vGram X j i :=
  real_inner_comm (X j) (X i)

private lemma diag (hx : Configuration X) (i : Fin n) : vGram X i i = 1 := by
  change ⟪X i,X i⟫ = 1
  rw [real_inner_self_eq_norm_sq, hx.2 i, one_pow]

private lemma lt (hx : Configuration X) {i j : Fin n} (hij : i ≠ j) : vGram X i j < 1 := by
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.1.ne hij)))
  rw [norm_sub_sq_real, hx.2 i, hx.2 j] at hp
  change ⟪X i,X j⟫ < 1
  linarith

private lemma triangle (F : Fin n → Fin n → ℝ) (d : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) =
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (F i j + F j i) := by
  simp only [Finset.sum_add_distrib, Finset.sum_filter]
  conv => rhs; rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp [d]
  · simp [h, not_lt.mpr h.le]

private lemma force (hs : Stationary f X) (i : Fin n) (w : E) (hw : ⟪X i,w⟫ = 0) :
    (∑ j, deriv f (vGram X i j) * ⟪w,X j⟫) = 0 := by
  let v : Points n := fun k => if k = i then w else 0
  have tv : Tangent X v := by
    intro k
    by_cases e : k = i
    · subst k; simpa [v] using hw
    · simp [v,e]
  let F := fun k j => deriv f (vGram X k j) * ⟪v k,X j⟫
  have d (k) : F k k = 0 := by
    unfold F
    rw [real_inner_comm (X k), tv k, mul_zero]
  have e : (∑ k, ∑ j, F k j) = firstVar f X v := by
    rw [triangle F d]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    unfold F edgeD
    rw [sym X j k, real_inner_comm (X k) (v j), mul_add]
    rfl
  rw [hs _ tv, Finset.sum_eq_single i] at e
  · simpa [F,v,vGram] using e
  · intro k _ hk
    simp [F, v, hk]
  · simp

/-- Row i of the equilibrium stress matrix. The diagonal term in the first
    summand cancels its own contribution in the second. -/
noncomputable def row (X : Points n) (f : ℝ → ℝ) (i j : Fin n) : ℝ :=
  deriv f (vGram X i j) -
    if j = i then ∑ k, deriv f (vGram X i k) * vGram X i k else 0

private lemma act (X : Points n) (f : ℝ → ℝ) (u : Vec n) (i : Fin n) :
    (∑ j, u j * row X f i j) =
    ∑ j, deriv f (vGram X i j) * (u j - vGram X i j * u i) := by
  simp only [row, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ => by ring

private lemma kernel (hx : Configuration X) (hs : Stationary f X) (i : Fin n) :
    (vGram X).mulVec (row X f i) = 0 := by
  funext k
  change (∑ j, vGram X k j * row X f i j) = 0
  rw [act _ _ (fun j => vGram X k j)]
  let w := X k - ⟪X i,X k⟫ • X i
  have hw : ⟪X i,w⟫ = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, hx.2 i]
  refine Eq.trans ?_ (force hs i w hw)
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [vGram,w]
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm (X i) (X k)]
  ring

private lemma rowSym (X : Points n) (f : ℝ → ℝ) (i j : Fin n) :
    row X f i j = row X f j i := by
  by_cases h : i = j
  · rw [h]
  simp only [row, ite_eq_right h, ite_eq_right (Ne.symm h), sym X i j]

/-- Put p = Ω1. Each row becomes proportional to p after applying H,
    since H vanishes on every zero-mass combination in the Gram kernel. -/
private lemma trace_nn (hn : 2 ≤ n) (hx : Configuration X) (hs : Stationary f X)
    (hp : ∀ t < 1, 0 < deriv f t)
    (H : GramMat n) (hf : galeFeasible (affineKernel X) H) :
    0 ≤ ∑ i, ∑ j, deriv f (vGram X i j) * (H i j - vGram X i j) := by
  let p : Vec n := fun i => ∑ j, row X f i j
  let s := ∑ i, p i
  have pSum : p = ∑ i, row X f i := by
    funext i
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => rowSym X f i j
  have ker : (vGram X).mulVec p = 0 := by
    rw [pSum, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => kernel hx hs i
  have total : 0 < s := by
    have each (i : Fin n) : p i =
        ∑ j, deriv f (vGram X i j) * (1 - vGram X i j) := by
      simpa only [one_mul, mul_one] using act X f (fun _ => 1) i
    have good (i j : Fin n) (h : i ≠ j) :
        0 < deriv f (vGram X i j) * (1-vGram X i j) :=
      mul_pos (hp _ (lt hx h)) (sub_pos.mpr (lt hx h))
    have nn (i j : Fin n) : 0 ≤ deriv f (vGram X i j) * (1-vGram X i j) := by
      by_cases h : i = j
      · subst j; simp [diag hx]
      · exact (good i j h).le
    unfold s
    simp_rw [each]
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => nn i j)
      ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun j _ => nn a j)
        ⟨b, Finset.mem_univ _, good a b (by simp [a,b])⟩⟩
  have scaled (i : Fin n) : s * ((H.mulVec (row X f i)) i) = p i * (H.mulVec p) i := by
    have mem : s • row X f i - p i • p ∈ affineKernel X := by
      constructor
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, ker,
          kernel hx hs, smul_zero, smul_zero, sub_zero]
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        change s * p i - p i * s = 0
        ring
    have e := hf.2.2 _ mem
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, sub_eq_zero] at e
    exact congrFun e i
  apply nonneg_of_mul_nonneg_right _ total
  rw [Finset.mul_sum]
  have psd := hf.1.dotProduct_mulVec_nonneg p
  rw [star_trivial] at psd
  refine le_trans psd (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← scaled i]
  congr 1
  change (∑ j, H i j * row X f i j) = _
  rw [act _ _ (fun j => H i j), hf.2.1 i]
  simp only [mul_one]

private lemma tangent (hM201 : M201) (hM202 : M202) (hf : Spectrum f) :
    (∀ t < 1, 0 < deriv f t) ∧
    ∀ x y : ℝ, x < 1 → y < 1 → x ≠ y → deriv f x * (y-x) < f y - f x := by
  obtain ⟨μ,c,hμ,e⟩ := (hM201 f).mp hf
  have h (x : ℝ) (hx : x < 1) : DifferentiableAt ℝ (Laplace μ) x := by
    simpa only [iteratedDeriv_zero] using (hM202 μ hμ 0 x hx).1
  have d (x : ℝ) (hx : x < 1) : deriv f x = deriv (Laplace μ) x := by
    apply HasDerivAt.deriv
    apply ((h x hx).hasDerivAt.const_add c).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact e _ ht
  have cv : StrictConvexOn ℝ (Set.Iio 1) (Laplace μ) := by
    refine strictConvexOn_of_deriv2_pos (convex_Iio _)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have u := (hM202 μ hμ 2 x (interior_subset hx)).2.2
    rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at u
    exact u
  constructor
  · intro t ht
    rw [d t ht, ← iteratedDeriv_one]
    exact (hM202 μ hμ 1 t ht).2.2
  intro x y hx hy hxy
  rw [d x hx, e x hx, e y hy]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have t := cv.lt_slope_of_hasDerivAt hx hy hlt (h x hx).hasDerivAt
    rw [slope_def_field] at t
    linarith [(lt_div_iff₀ (sub_pos.mpr hlt)).mp t]
  · have t := cv.slope_lt_of_hasDerivAt hy hx hgt (h x hx).hasDerivAt
    rw [slope_def_field] at t
    linarith [(div_lt_iff₀ (sub_pos.mpr hgt)).mp t]

private lemma ordered (H : GramMat n) (hh : H.PosSemidef) (hd : ∀ i, H i i = 1)
    (f : ℝ → ℝ) : (∑ i, ∑ j, (f (H i j) - f 1)) =
      2*galeCost f H - 2*galeCost (fun _ => f 1) H := by
  have symH (i j) : H j i = H i j := by simpa using hh.isHermitian.apply i j
  rw [triangle (fun i j => f (H i j) - f 1) (by simp [hd])]
  unfold galeCost
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symH i j]
  ring

private lemma gram_psd (Y : Points n) : (vGram Y).PosSemidef :=
  Matrix.posSemidef_gram ℝ Y

private lemma unique (hM201 : M201) (hM202 : M202) (hn : 2 ≤ n)
    (hx : Configuration X) (hf : Spectrum f) (hs : Stationary f X)
    (H : GramMat n) (feas : galeFeasible (affineKernel X) H)
    (before : beforeContact H (Set.Ico (-1) 1)) (ne : H ≠ vGram X) :
    galeCost f (vGram X) < galeCost f H := by
  obtain ⟨hp, tan⟩ := tangent hM201 hM202 hf
  have off (i j : Fin n) (e : vGram X i j ≠ H i j) :
      deriv f (vGram X i j)*(H i j - vGram X i j) <
        (f (H i j)-f 1) - (f (vGram X i j)-f 1) := by
    have h : i ≠ j := by
      rintro rfl
      exact e ((diag hx _).trans (feas.2.1 _).symm)
    have hH : H i j < 1 := by
      rcases lt_or_gt_of_ne h with h | h
      · exact (before i j h).2
      · have symH : H i j = H j i := by simpa using feas.1.isHermitian.apply j i
        rw [symH]
        exact (before j i h).2
    linarith [tan _ _ (lt hx h) hH e]
  have weak (i j : Fin n) :
      deriv f (vGram X i j)*(H i j - vGram X i j) ≤
        (f (H i j)-f 1) - (f (vGram X i j)-f 1) := by
    by_cases e : vGram X i j = H i j
    · simp [e]
    exact (off i j e).le
  obtain ⟨i,j,neq⟩ : ∃ i j, vGram X i j ≠ H i j := by
    by_contra! all
    exact ne (Matrix.ext fun i j => (all i j).symm)
  have h : 0 < ∑ i, ∑ j, ((f (H i j)-f 1) - (f (vGram X i j)-f 1)) :=
    lt_of_le_of_lt (trace_nn hn hx hs hp H feas)
      (Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum fun l _ => weak k l)
        ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun l _ => weak i l)
          ⟨j, Finset.mem_univ _, off i j neq⟩⟩)
  have hs' : 0 < (∑ i, ∑ j, (f (H i j)-f 1)) -
      ∑ i, ∑ j, (f (vGram X i j)-f 1) := by
    simpa only [Finset.sum_sub_distrib] using h
  rw [ordered H feas.1 feas.2.1, ordered _ (gram_psd X) (diag hx)] at hs'
  have const : galeCost (fun _ => f 1) H = galeCost (fun _ => f 1) (vGram X) := rfl
  linarith

end M134Proof

theorem verifiedM134 (hM201 : M201) (hM202 : M202) : M134 := by
  intro n X f hn hx hf hs
  have uniq := M134Proof.unique hM201 hM202 hn hx hf hs
  refine ⟨uniq, ?_⟩
  intro σ
  constructor
  · intro h
    apply Submodule.ext
    intro x
    change ((vGram (X ∘ σ)).mulVec x = 0 ∧ ∑ i, x i = 0) ↔
      ((vGram X).mulVec x = 0 ∧ ∑ i, x i = 0)
    rw [h]
  intro h
  let Y := X ∘ σ
  have hy : Configuration Y := ⟨hx.1.comp σ.injective, fun i => hx.2 (σ i)⟩
  have feas : galeFeasible (affineKernel X) (vGram Y) := by
    rw [← h]
    exact ⟨M134Proof.gram_psd Y, M134Proof.diag hy, fun _ hmem => hmem.1⟩
  have before : beforeContact (vGram Y) (Set.Ico (-1) 1) := by
    intro i j hij
    refine ⟨?_, M134Proof.lt hy hij.ne⟩
    change -1 ≤ ⟪Y i,Y j⟫
    simpa [hy.2 i, hy.2 j] using (abs_le.mp (abs_real_inner_le_norm (Y i) (Y j))).1
  by_contra bad
  have he : shape Y = shape X :=
    (shape_eq_iff Y X).mpr ⟨LinearIsometryEquiv.refl ℝ E, σ, fun _ => rfl⟩
  have cost : galeCost f (vGram Y) = galeCost f (vGram X) :=
    energy_eq_of_shape_eq (dot f) (fun x y => by unfold dot; rw [real_inner_comm])
      (fun Q x y => by unfold dot; rw [Q.inner_map_map]) he
  exact (uniq _ feas before bad).ne cost.symm

end Sphere.Proofs
