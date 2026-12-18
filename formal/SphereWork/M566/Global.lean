import SphereTasks.Part3
import SphereTasks.Part5

noncomputable section
open Filter Set
open scoped RealInnerProductSpace Topology BigOperators

namespace Sphere.Proofs
open Sphere Sphere.Tasks

/-! ## Auxiliary development for M566 -/

set_option maxHeartbeats 1000000

namespace M566Aux

/-- The penalised energy written as an explicit exponential sum. -/
def Eng (H : ℝ) (X : Points 7) : ℝ :=
  (1/H) * ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
    Real.exp (H * (⟪X i, X j⟫ - qRef))

lemma designForce_apply (H t : ℝ) : designForce H t = (1/H) * Real.exp (H * (t - qRef)) := by
  simp [designForce, cappedPot]

lemma energy_eq (H : ℝ) (X : Points 7) : Energy (dot (designForce H)) X = Eng H X := by
  unfold Energy Eng dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [designForce_apply]

lemma sum_lt_flip (g : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, g i j = g j i) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => j < i), g i j)
      = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), g i j := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a < b
  · simp [h, hsym b a]
  · by_cases h2 : b < a
    · simp [h]
    · have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h)
      subst hab; simp

lemma sum_erase_split (g : Fin 7 → Fin 7 → ℝ) (i : Fin 7) :
    (∑ j ∈ Finset.univ.erase i, g i j)
      = (∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), g i j)
        + (∑ j ∈ Finset.univ.filter (fun j : Fin 7 => j < i), g i j) := by
  rw [← Finset.sum_union]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true, true_and, ne_eq]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with h' | h'
      · exact Or.inr h'
      · exact Or.inl h'
    · rintro (h | h)
      · exact ne_of_gt h
      · exact ne_of_lt h
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega

lemma two_mul_energy (f : ℝ → ℝ) (X : Points 7) :
    2 * Energy (dot f) X = ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, f ⟪X i, X j⟫ := by
  set g : Fin 7 → Fin 7 → ℝ := fun i j => f ⟪X i, X j⟫ with hg
  have hsym : ∀ i j, g i j = g j i := by
    intro i j; simp [hg, real_inner_comm]
  set S := ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), g i j
  have h1 : ∀ i : Fin 7, (∑ j ∈ Finset.univ.erase i, g i j)
      = (∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), g i j)
        + (∑ j ∈ Finset.univ.filter (fun j : Fin 7 => j < i), g i j) := sum_erase_split g
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  rw [Finset.sum_add_distrib, sum_lt_flip g hsym]
  have : Energy (dot f) X = S := rfl
  rw [this]; ring


/-! ### Invariance of the energy under the shape equivalence -/

lemma sum_erase_perm (G : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)) (i : Fin 7) :
    (∑ j ∈ Finset.univ.erase i, G (σ j)) = ∑ j ∈ Finset.univ.erase (σ i), G j := by
  refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h => hj (σ.injective h)
  · intro j1 _ j2 _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    refine ⟨σ.symm j, ?_, by simp⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    exact hj (by rw [← h]; simp)
  · intro j _
    rfl

lemma energy_comp_perm (f : ℝ → ℝ) (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    Energy (dot f) (fun i => X (σ i)) = Energy (dot f) X := by
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [two_mul_energy, two_mul_energy]
  trans ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase (σ i), f ⟪X (σ i), X j⟫
  · exact Finset.sum_congr rfl fun i _ => sum_erase_perm (fun j => f ⟪X (σ i), X j⟫) σ i
  · exact Equiv.sum_comp σ (fun i => ∑ j ∈ Finset.univ.erase i, f ⟪X i, X j⟫)

lemma energy_comp_rot (f : ℝ → ℝ) (X : Points 7) (Q : O) :
    Energy (dot f) (fun i => Q (X i)) = Energy (dot f) X := by
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [two_mul_energy, two_mul_energy]
  simp only [Q.inner_map_map]

lemma energy_shape (f : ℝ → ℝ) {X Y : Points 7} (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  have hX : X = fun i => Q (Y (σ i)) := funext hQ
  rw [hX, energy_comp_rot, energy_comp_perm]

lemma Eng_shape (H : ℝ) {X Y : Points 7} (h : shape X = shape Y) : Eng H X = Eng H Y := by
  rw [← energy_eq, ← energy_eq]
  exact energy_shape (designForce H) h

/-! ### Compactness of the design space and the shape distance -/

lemma design7_isClosed : IsClosed {X : Points 7 | design7 X} := by
  have h1 : {X : Points 7 | design7 X}
      = {X : Points 7 | UnitPoints X} ∩ {X : Points 7 | IsDesign2 X} := rfl
  rw [h1]
  refine IsClosed.inter ?_ ?_
  · have : {X : Points 7 | UnitPoints X} = ⋂ i : Fin 7, {X : Points 7 | ‖X i‖ = 1} := by
      ext X; simp [UnitPoints]
    rw [this]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i).norm continuous_const
  · have hc : IsClosed {X : Points 7 | Centered X} := by
      have : {X : Points 7 | Centered X} = {X : Points 7 | (∑ i, X i) = 0} := rfl
      rw [this]
      exact isClosed_eq (by fun_prop : Continuous fun X : Points 7 => (∑ i, X i)) continuous_const
    have hm : IsClosed {X : Points 7 | ∀ a b : Fin 3,
        (∑ i, X i a * X i b) = if a = b then (7:ℝ)/3 else 0} := by
      have : {X : Points 7 | ∀ a b : Fin 3, (∑ i, X i a * X i b) = if a = b then (7:ℝ)/3 else 0}
          = ⋂ a : Fin 3, ⋂ b : Fin 3,
              {X : Points 7 | (∑ i, X i a * X i b) = if a = b then (7:ℝ)/3 else 0} := by
        ext X; simp
      rw [this]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      exact isClosed_eq (by fun_prop : Continuous fun X : Points 7 => (∑ i, X i a * X i b)) continuous_const
    exact hc.inter hm

lemma design7_isCompact : IsCompact {X : Points 7 | design7 X} := by
  refine (isCompact_closedBall (0 : Points 7) 1).of_isClosed_subset design7_isClosed ?_
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hX.1 i).le

/-- The weak shape distance is controlled by the pointwise distance. -/
lemma shape_dist_le_norm (X Y : Points 7) : dist (shape X) (shape Y) ≤ ‖X - Y‖ := by
  have h : ∀ i, ‖X i - Y i‖ ≤ ‖X - Y‖ := fun i => norm_le_pi_norm (X - Y) i
  have h' : dist (shape X) (shape Y) ≤ ‖X - Y‖ := by
    refine (shape_dist_le_iff X Y (norm_nonneg _)).mpr ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
    simpa using h i
  exact h'

lemma lipschitz_shapeDist :
    LipschitzWith 1 (fun X : Points 7 => dist (shape X) (shape reference7)) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : dist (shape X) (shape Y) ≤ ‖X - Y‖ := shape_dist_le_norm X Y
  rw [← dist_eq_norm] at h1
  have hA : dist (shape X) (shape reference7)
      ≤ dist (shape X) (shape Y) + dist (shape Y) (shape reference7) := dist_triangle _ _ _
  have hB : dist (shape Y) (shape reference7)
      ≤ dist (shape Y) (shape X) + dist (shape X) (shape reference7) := dist_triangle _ _ _
  rw [dist_comm (shape Y) (shape X)] at hB
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma continuous_shapeDist : Continuous fun X : Points 7 => dist (shape X) (shape reference7) :=
  lipschitz_shapeDist.continuous

/-! ### The maximal inner product -/

lemma innerValues_finite (X : Points 7) : (InnerValues X).Finite := by
  refine (Set.finite_range fun a : Fin 7 × Fin 7 => ⟪X a.1, X a.2⟫).subset ?_
  rintro t ⟨i, j, _, rfl⟩
  exact ⟨(i, j), rfl⟩

lemma le_maxDot (X : Points 7) {i j : Fin 7} (hij : i < j) : ⟪X i, X j⟫ ≤ maxDot X :=
  le_csSup (innerValues_finite X).bddAbove ⟨i, j, hij, rfl⟩

lemma maxDot_le_of_forall (X : Points 7) {c : ℝ}
    (h : ∀ i j : Fin 7, i < j → ⟪X i, X j⟫ ≤ c) : maxDot X ≤ c := by
  refine csSup_le ?_ ?_
  · exact ⟨⟪X 0, X 1⟫, 0, 1, by decide, rfl⟩
  · rintro t ⟨i, j, hij, rfl⟩
    exact h i j hij

/-- If the maximal inner product exceeds `c`, some pair exceeds `c`. -/
lemma exists_pair_lt_maxDot (X : Points 7) {c : ℝ} (h : c < maxDot X) :
    ∃ i j : Fin 7, i < j ∧ c < ⟪X i, X j⟫ := by
  by_contra hh
  push Not at hh
  exact not_lt.mpr (maxDot_le_of_forall X hh) h

/-- Uniform gap on the complement of a neighbourhood of the reference shape. -/
lemma exists_gap (hM325 : M325) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : Points 7, design7 X → r ≤ dist (shape X) (shape reference7) →
      qRef + δ ≤ maxDot X := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ X : Points 7, design7 X ∧ r ≤ dist (shape X) (shape reference7)
      ∧ maxDot X < qRef + 1/((n:ℝ)+1) := by
    intro n
    obtain ⟨X, hX1, hX2, hX3⟩ := hcon (1/((n:ℝ)+1)) (by positivity)
    exact ⟨X, hX1, hX2, hX3⟩
  choose Xn hXd hXr hXm using hseq
  obtain ⟨Xinf, hXinf, φ, hφ, hlim⟩ := design7_isCompact.tendsto_subseq (fun n => hXd n)
  have hmax : ∀ i j : Fin 7, i < j → ⟪Xinf i, Xinf j⟫ ≤ qRef := by
    intro i j hij
    have h1 : Tendsto (fun n => Xn (φ n) i) atTop (𝓝 (Xinf i)) :=
      ((continuous_apply i : Continuous fun Y : Points 7 => Y i).tendsto Xinf).comp hlim
    have h2 : Tendsto (fun n => Xn (φ n) j) atTop (𝓝 (Xinf j)) :=
      ((continuous_apply j : Continuous fun Y : Points 7 => Y j).tendsto Xinf).comp hlim
    have ht : Tendsto (fun n => ⟪Xn (φ n) i, Xn (φ n) j⟫) atTop (𝓝 ⟪Xinf i, Xinf j⟫) :=
      h1.inner h2
    have hb : ∀ n, ⟪Xn (φ n) i, Xn (φ n) j⟫ ≤ qRef + 1/(((φ n : ℕ):ℝ)+1) :=
      fun n => (le_maxDot (Xn (φ n)) hij).trans (hXm (φ n)).le
    have hc : Tendsto (fun n : ℕ => qRef + 1/(((φ n : ℕ):ℝ)+1)) atTop (𝓝 qRef) := by
      have h0 : Tendsto (fun n : ℕ => 1/(((n:ℕ):ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := (tendsto_const_nhds (x := qRef)).add (h0.comp hφ.tendsto_atTop)
      simpa using h1
    exact le_of_tendsto_of_tendsto ht hc (Eventually.of_forall hb)
  have hXeq : shape Xinf = shape reference7 := by
    have hle : qRef ≤ maxDot Xinf := (hM325.2.2.1 Xinf hXinf).1
    exact (hM325.2.2.1 Xinf hXinf).2.mp (le_antisymm (maxDot_le_of_forall Xinf hmax) hle)
  have hD0 : dist (shape Xinf) (shape reference7) = 0 := by rw [hXeq, dist_self]
  have hDlim : Tendsto (fun n => dist (shape (Xn (φ n))) (shape reference7)) atTop
      (𝓝 (dist (shape Xinf) (shape reference7))) :=
    (continuous_shapeDist.tendsto Xinf).comp hlim
  have hge : r ≤ dist (shape Xinf) (shape reference7) :=
    ge_of_tendsto hDlim (Eventually.of_forall fun n => hXr (φ n))
  rw [hD0] at hge
  linarith



/-! ### Pair sums over the `i < j` index set -/

def psum (f : Fin 7 → Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), f i j

lemma psum_const (c : ℝ) : psum (fun _ _ => c) = 21 * c := by
  unfold psum
  have hnat : (∑ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => i < j)).card) = 21 := by
    decide
  calc (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), c)
      = ∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ) * c := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ)) * c := by
        rw [Finset.sum_mul]
    _ = 21 * c := by
        congr 1
        exact_mod_cast hnat

lemma psum_mono {f g : Fin 7 → Fin 7 → ℝ} (h : ∀ i j : Fin 7, i < j → f i j ≤ g i j) :
    psum f ≤ psum g := by
  unfold psum
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact h i j hj

lemma psum_le_const {f : Fin 7 → Fin 7 → ℝ} {c : ℝ} (h : ∀ i j : Fin 7, i < j → f i j ≤ c) :
    psum f ≤ 21 * c := by
  have := psum_mono (g := fun _ _ => c) h
  simpa [psum_const] using this

lemma psum_nonneg {f : Fin 7 → Fin 7 → ℝ} (h : ∀ i j : Fin 7, i < j → 0 ≤ f i j) :
    0 ≤ psum f := by
  unfold psum
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact h i j hj

lemma le_psum {f : Fin 7 → Fin 7 → ℝ} (hf : ∀ i j : Fin 7, i < j → 0 ≤ f i j)
    {i0 j0 : Fin 7} (h0 : i0 < j0) : f i0 j0 ≤ psum f := by
  unfold psum
  have hinner : f i0 j0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i0 < j), f i0 j := by
    refine Finset.single_le_sum (f := fun j => f i0 j) (fun j hj => ?_) (by simp [h0])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hf i0 j hj
  refine le_trans hinner ?_
  refine Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), f i j)
    (fun i _ => ?_) (Finset.mem_univ i0)
  exact Finset.sum_nonneg fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hf i j hj

lemma eng_eq_psum (H : ℝ) (X : Points 7) :
    Eng H X = (1/H) * psum (fun i j => Real.exp (H * (⟪X i, X j⟫ - qRef))) := rfl

/-! ### Exponential inequalities -/

lemma exp_ge_linear (x : ℝ) : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

lemma exp_le_one_of_nonpos {x : ℝ} (h : x ≤ 0) : Real.exp x ≤ 1 :=
  Real.exp_le_one_iff.mpr h

lemma exp_ge_quadratic {x : ℝ} (hx : 0 ≤ x) : 1 + x + x^2/2 ≤ Real.exp x :=
  Real.quadratic_le_exp_of_nonneg hx

lemma exp_ge_cubic {x : ℝ} (hx : |x| ≤ 1) : 1 + x + x^2/4 ≤ Real.exp x := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x^2/2 := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  have hcoef : ((↑(Nat.succ 3) : ℝ) / ((↑(Nat.factorial 3) : ℝ) * ((3:ℕ):ℝ))) = 2/9 := by
    norm_num
  rw [hcoef] at h
  have hx2 : |x|^3 ≤ x^2 := by
    have h1 : |x|^3 = x^2 * |x| := by
      rw [pow_three, ← sq_abs x]; ring
    rw [h1]
    nlinarith [abs_nonneg x, hx]
  have hle : |x|^3 * (2/9) ≤ x^2/4 := by nlinarith [sq_nonneg x]
  have := (abs_sub_le_iff.mp h).2
  linarith

/-! ### The complement bound -/

lemma reference_exp_bound (hM320 : M320) (H : ℝ) (hH : 0 ≤ H) :
    psum (fun i j : Fin 7 => Real.exp (H * (⟪reference7 i, reference7 j⟫ - qRef))) ≤ 21 := by
  have h := psum_le_const (f := fun i j : Fin 7 => Real.exp (H * (⟪reference7 i, reference7 j⟫ - qRef)))
    (c := 1) (fun i j hij => ?_)
  simpa using h
  have hmax := hM320.2.2.2.1.1
  have := hmax i j hij
  exact exp_le_one_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hH (by linarith))

lemma Eng_ref_le (hM320 : M320) (H : ℝ) (hH : 0 ≤ H) : Eng H reference7 ≤ 21 / H := by
  rw [eng_eq_psum]
  have := reference_exp_bound hM320 H hH
  calc (1/H) * psum (fun i j : Fin 7 => Real.exp (H * (⟪reference7 i, reference7 j⟫ - qRef)))
      ≤ (1/H) * 21 := by gcongr
    _ = 21/H := by ring


/-! ### Attainment of the maximal inner product -/

def pairs : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p => p.1 < p.2)

lemma pairs_nonempty : pairs.Nonempty := ⟨(0, 1), by simp [pairs]⟩

lemma innerValues_eq_image (X : Points 7) :
    InnerValues X = ↑(pairs.image (fun p : Fin 7 × Fin 7 => ⟪X p.1, X p.2⟫)) := by
  ext t
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, j), by simp [pairs, h], rfl⟩
  · intro ht
    obtain ⟨p, hp, hpt⟩ := Finset.mem_image.mp ht
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨p.1, p.2, hp, hpt.symm⟩

lemma maxDot_mem (X : Points 7) : maxDot X ∈ InnerValues X := by
  have hne : (pairs.image (fun p : Fin 7 × Fin 7 => ⟪X p.1, X p.2⟫)).Nonempty :=
    pairs_nonempty.image _
  have h := hne.csSup_mem
  change sSup (InnerValues X) ∈ InnerValues X
  rw [innerValues_eq_image]
  exact Finset.mem_coe.mpr h

lemma exists_max_pair (X : Points 7) :
    ∃ i j : Fin 7, i < j ∧ maxDot X = ⟪X i, X j⟫ := by
  have h := maxDot_mem X
  rw [innerValues_eq_image] at h
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact ⟨p.1, p.2, hp, hpe.symm⟩

/-! ### The complement bound -/

set_option maxHeartbeats 10000000 in
lemma complement_bound (hM320 : M320) (hM325 : M325) {r : ℝ} (hr : 0 < r) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ X : Points 7, design7 X →
      r ≤ dist (shape X) (shape reference7) → Eng H reference7 + 1 ≤ Eng H X := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_gap hM325 hr
  refine ⟨max (64/δ) (64/δ^2) + 2, fun H hH X hX hXr => ?_⟩
  have hδnonneg : 0 ≤ δ := hδpos.le
  have hmax1 : 64/δ ≤ max (64/δ) (64/δ^2) := le_max_left _ _
  have hmax2 : 64/δ^2 ≤ max (64/δ) (64/δ^2) := le_max_right _ _
  have hpos1 : 0 ≤ 64/δ := by positivity
  have hpos2 : 0 ≤ 64/δ^2 := by positivity
  have hH2 : 2 ≤ H := by linarith
  have hHd : 64/δ ≤ H := by linarith
  have hHd2 : 64/δ^2 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  obtain ⟨i, j, hij, hmaxeq⟩ := exists_max_pair X
  have hmaxge : qRef + δ ≤ ⟪X i, X j⟫ :=
    le_of_le_of_eq (hδ X hX hXr) hmaxeq
  have hexp : Real.exp (H * δ) ≤ Real.exp (H * (⟪X i, X j⟫ - qRef)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hHpos.le)
  have hsingle : Real.exp (H * (⟪X i, X j⟫ - qRef)) ≤
      psum (fun i j : Fin 7 => Real.exp (H * (⟪X i, X j⟫ - qRef))) :=
    le_psum (f := fun i j : Fin 7 => Real.exp (H * (⟪X i, X j⟫ - qRef)))
      (fun i j _ => Real.exp_nonneg _) hij
  have hEngX : (1/H) * Real.exp (H * δ) ≤ Eng H X := by
    rw [eng_eq_psum]
    exact mul_le_mul_of_nonneg_left (hexp.trans hsingle) (by positivity)
  have hEngref := Eng_ref_le hM320 H hHpos.le
  have hHδ2 : 64 ≤ H * δ^2 := by
    exact (div_le_iff₀ (by positivity : (0:ℝ) < δ^2)).mp hHd2
  have hsquare : 21 * H ≤ (H * δ)^2 / 2 := by
    have hnonneg : 0 ≤ H * (H * δ^2 - 64) := mul_nonneg hHpos.le (by linarith)
    have heq : (H * δ)^2 / 2 = (H * (H * δ^2)) / 2 := by ring
    rw [heq]
    nlinarith
  have hmain : 21 + H ≤ Real.exp (H * δ) := by
    have hHδ_nonneg : 0 ≤ H * δ := mul_nonneg hHpos.le hδnonneg
    have hq := Real.quadratic_le_exp_of_nonneg hHδ_nonneg
    linarith
  have hdiv : 21/H + 1 ≤ (1/H) * Real.exp (H * δ) := by
    have e1 : (21:ℝ)/H + 1 = (21 + H)/H := by field_simp
    have e2 : (1/H) * Real.exp (H * δ) = Real.exp (H * δ)/H := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hmain hHpos.le
  linarith

end M566Aux

end Sphere.Proofs

