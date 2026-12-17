import SphereTasks.Part2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal

namespace Sphere.Proofs
open Sphere.Tasks

namespace M200Aux

abbrev U := Icc (0:ℝ) 1

abbrev Jets := ℕ → ℝ → ℝ

structure Good (F : Jets) : Prop where
  nn : ∀ k x, 0 < x → 0 ≤ F k x
  der : ∀ k x, 0 < x → HasDerivAt (F k) (-F (k+1) x) x

def signed (V : ℝ → ℝ) : Jets := fun k x => (-1:ℝ)^k * iteratedDeriv k V x

lemma initial {V : ℝ → ℝ} (h : Admissible V) : Good (signed V) := by
  refine ⟨fun k x hx => (h.2 k x hx).2,?_⟩
  intro k x hx
  unfold signed
  rw [iteratedDeriv_succ,pow_succ,mul_neg_one,neg_mul,neg_neg]
  exact (h.2 k x hx).1.hasDerivAt.const_mul _

def dif (u : ℝ) : ℕ → Jets → Jets
  | 0,F => F
  | n+1,F => fun k x => dif u n F k x - dif u n F k (x+u)

lemma dif_good {F : Jets} (hf : Good F) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Good (dif u n F) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    refine ⟨?_,?_⟩
    · intro k x hx
      have hm : AntitoneOn (dif u n F k) (Ioi 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -dif u n F (k+1) t)
          (convex_Ioi _) (fun t ht => (ih.der k t ht).continuousAt.continuousWithinAt)
          (fun t ht => (ih.der k t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => neg_nonpos.mpr (ih.nn (k+1) t (interior_subset ht)))
      exact sub_nonneg.mpr (hm hx (add_pos hx hu) (le_add_of_nonneg_right hu.le))
    · intro k x hx
      simp only [dif,neg_sub]
      have hd := (ih.der k x hx).sub ((ih.der k (x+u) (add_pos hx hu)).comp_add_const x u)
      rw [neg_sub_neg] at hd
      exact hd

abbrev Table := ℕ → ℕ → ℝ

/-- A table of the differences used for Bernstein weights, with one
    row of differences and one column shift at each branch. -/
structure Pascal (A : Table) : Prop where
  nn : ∀ i j, 0 ≤ A i j
  add : ∀ i j, A (i+1) j + A i (j+1) = A i j

def B (A : Table) : ℕ → ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0,i,j,f => A i j * f 0
  | n+1,i,j,f => B A n (i+1) j f + B A n i (j+1) (fun l => f (l+1))

variable {A : Table}

lemma B_add (A : Table) (n i j : ℕ) (f g : ℕ → ℝ) :
    B A n i j (fun l => f l + g l) = B A n i j f + B A n i j g := by
  induction n generalizing i j f g with
  | zero => simp [B,mul_add]
  | succ n ih =>
    simp only [B]
    rw [ih,ih i (j+1) (fun l => f (l+1)) (fun l => g (l+1))]
    ring

lemma B_mul (A : Table) (n i j : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    B A n i j (fun l => c * f l) = c * B A n i j f := by
  induction n generalizing i j f with
  | zero => simp only [B]; ring
  | succ n ih =>
    simp only [B]
    rw [ih,ih i (j+1) (fun l => f (l+1)),mul_add]

lemma B_const (ha : Pascal A) (n i j : ℕ) (c : ℝ) :
    B A n i j (fun _ => c) = A i j * c := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => rw [B,ih,ih,← add_mul,ha.add]

lemma B_mono (ha : Pascal A) (n i j : ℕ) {f g : ℕ → ℝ} (h : ∀ l ≤ n, f l ≤ g l) :
    B A n i j f ≤ B A n i j g := by
  induction n generalizing i j f g with
  | zero => exact mul_le_mul_of_nonneg_left (h 0 le_rfl) (ha.nn _ _)
  | succ n ih =>
    rw [B,B]
    exact add_le_add (ih _ _ (fun l hl => h l (Nat.le_succ_of_le hl)))
      (ih _ _ (fun l hl => h (l+1) (Nat.succ_le_succ hl)))

/-- Marking one successful draw is the falling-factorial induction in
    one step; this avoids expanding any factorial ratios. -/
lemma size_bias (A : Table) (n i j : ℕ) (f : ℕ → ℝ) :
    B A (n+1) i j (fun l => (l:ℝ) * f l) =
      (n+1:ℝ) * B A n i (j+1) (fun l => f (l+1)) := by
  induction n generalizing i j f with
  | zero => simp [B]
  | succ n ih =>
    rw [B,ih]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [B_add A _ _ _ (fun l => (l:ℝ)*f (l+1)) (fun l => f (l+1)),
      ih _ _ (fun l => f (l+1))]
    simp only [B]
    ring

def tab (V : ℝ → ℝ) (a u : ℝ) : Table :=
  fun i j => dif u i (signed V) 0 (a + j*u)

lemma of_admissible {V : ℝ → ℝ} (h : Admissible V) {a u : ℝ} (ha : 0 < a)
    (hu : 0 < u) : Pascal (tab V a u) := by
  refine ⟨fun i j => (dif_good (initial h) hu i).nn 0 _ (by positivity),?_⟩
  intro i j
  simp only [tab,dif,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,sub_add_cancel]

lemma tab_zero (V : ℝ → ℝ) (a u : ℝ) (k : ℕ) : tab V a u 0 k = V (a + k*u) := by
  simp [tab,dif,signed]

def grid (n k l : ℕ) : ℝ := ((l:ℝ)/n)^k

lemma grid_step (A : Table) (n i j k : ℕ) :
    B A (n+1) i j (grid (n+1) (k+1)) =
      B A n i (j+1) (fun l => grid (n+1) k (l+1)) := by
  have eq : grid (n+1) (k+1) =
      fun l : ℕ => ((n:ℝ)+1)⁻¹ * ((l:ℝ) * grid (n+1) k l) := by
    funext l
    simp only [grid,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  rw [eq,B_mul,size_bias,inv_mul_cancel_left₀ (by positivity)]

lemma pow_gap {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ 1) (k : ℕ) :
    y^k ≤ x^k + k * (y-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih (hx.trans hy)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_one₀ hx (hy.trans hz) (n := k))
      (sub_nonneg.mpr hy)
    have h3 := mul_le_mul_of_nonneg_left hz
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hy))
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith

lemma grid_close {n l : ℕ} (hn : 0 < n) (hl : l ≤ n) (k : ℕ) :
    grid n k l ≤ grid (n+1) k (l+1) ∧
    grid (n+1) k (l+1) ≤ grid n k l + k/((n:ℝ)+1) := by
  have hu : (l:ℝ) ≤ n := by exact_mod_cast hl
  have hp : 0 < (n:ℝ) := by positivity
  have hq : 0 < (n:ℝ)+1 := by positivity
  have h0 : 0 ≤ (l:ℝ)/n := by positivity
  have h1 : (l:ℝ)/n ≤ (l+1:ℝ)/(n+1:ℝ) := by
    rw [div_le_div_iff₀ hp hq]
    linarith
  have h2 : (l+1:ℝ)/(n+1:ℝ) ≤ 1 := (div_le_one hq).mpr (by linarith)
  have h3 : (l+1:ℝ)/(n+1:ℝ) - (l:ℝ)/n ≤ 1/((n:ℝ)+1) := by
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) l]
  simp only [grid,Nat.cast_add,Nat.cast_one]
  refine ⟨pow_le_pow_left₀ h0 h1 _,(pow_gap h0 h1 h2 k).trans ?_⟩
  rw [div_eq_mul_one_div (k:ℝ)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h3 (by positivity)) _

lemma convergence (ha : Pascal A) (i j k : ℕ) :
    Tendsto (fun n => B A n i j (grid n k)) atTop (𝓝 (A i (j+k))) := by
  induction k generalizing j with
  | zero =>
    have eg (n : ℕ) : grid n 0 = fun _ => 1 := by funext; simp [grid]
    simp only [eg,B_const ha,mul_one,add_zero]
    exact tendsto_const_nhds
  | succ k ih =>
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [grid_step,show j + (k+1) = j+1+k by omega]
    have hz : Tendsto (fun n : ℕ => A i (j+1) * (k/((n:ℝ)+1))) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
        tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
          tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds (x := (k:ℝ))).div_atTop ht).const_mul (A i (j+1))
    have hu := (ih (j+1)).add hz
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ih (j+1)) hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact B_mono ha _ _ _ (fun l hl => (grid_close hn hl k).1)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [← B_const ha n i (j+1),← B_add]
      exact B_mono ha _ _ _ (fun l hl => (grid_close hn hl k).2)

lemma intU {μ : Measure U} [IsFiniteMeasure μ] {f : U → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  simpa using hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

lemma realize (ha : Pascal A) (n i j : ℕ) (g : ℕ → U) :
    ∃ μ : Measure U, IsFiniteMeasure μ ∧
      ∀ f : U → ℝ, Continuous f → (∫ x, f x ∂μ) = B A n i j (f ∘ g) := by
  induction n generalizing i j g with
  | zero =>
    refine ⟨ENNReal.ofReal (A i j) • Measure.dirac (g 0),?_,?_⟩
    · constructor
      simp [ENNReal.ofReal_lt_top]
    · intro f _
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (ha.nn i j)]
      rfl
  | succ n ih =>
    obtain ⟨μ,hμ,e⟩ := ih (i+1) j g
    obtain ⟨ν,hν,h⟩ := ih i (j+1) (fun l => g (l+1))
    refine ⟨μ+ν,inferInstance,?_⟩
    intro f hf
    rw [integral_add_measure (intU hf) (intU hf),e f hf,h f hf,B]
    rfl

lemma compact_limit (μ : ℕ → Measure U) (hm : ∀ n, IsFiniteMeasure (μ n))
    (c : ℝ) (hc : ∀ n, (∫ _x, (1:ℝ) ∂μ n) = c) :
    ∃ ν : Measure U, IsFiniteMeasure ν ∧
      ∀ f : U → ℝ, Continuous f → ∀ a : ℝ,
        Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 a) → (∫ x, f x ∂ν) = a := by
  let m : ℕ → FiniteMeasure U := fun n => ⟨μ n,hm n⟩
  have hmem (n : ℕ) : (m n).mass ≤ c.toNNReal := by
    have e := hc n
    rw [integral_const,smul_eq_mul,mul_one] at e
    rw [← e]
    change ((μ n) univ).toNNReal ≤ _
    simp [Measure.real]
  have hcpt := isCompact_setOfPred_finiteMeasure_le_of_compactSpace U c.toNNReal
  obtain ⟨ν,_,hv⟩ := hcpt.exists_clusterPt (f := map m atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hmem)))
  refine ⟨ν,ν.property,?_⟩
  intro f hf a ht
  let G : FiniteMeasure U → ℝ := fun p => ∫ x, f x ∂p
  have cg : Continuous G :=
    FiniteMeasure.continuous_integral_continuousMap (⟨f,hf⟩ : C(U,ℝ))
  let _ : (𝓝 ν ⊓ map m atTop).NeBot := hv
  have eg : Tendsto G (map m atTop) (𝓝 a) := tendsto_map'_iff.mpr ht
  exact tendsto_nhds_unique ((cg.tendsto ν).mono_left inf_le_left) (eg.mono_left inf_le_right)

def node (m n l : ℕ) : U :=
  ⟨(min ((l:ℝ)/n) 1)^m,pow_nonneg (le_min (by positivity) zero_le_one) _,
    pow_le_one₀ (le_min (by positivity) zero_le_one) (min_le_right _ _)⟩

lemma pow_cont {t : ℝ} (ht : 0 ≤ t) : Continuous (fun y : U => y.val^t) :=
  (Real.continuous_rpow_const ht).comp continuous_subtype_val

lemma grid_exact (ha : Pascal A) (m : ℕ) (hm : 0 < m) :
    ∃ ν : Measure U, IsFiniteMeasure ν ∧ ∀ k : ℕ,
      (∫ x, x.val^((k:ℝ)/m) ∂ν) = A 0 k := by
  choose μ hμ e using fun n => realize ha n 0 0 (node m n)
  have hn n : (∫ _ : U, (1:ℝ) ∂μ n) = A 0 0 := by
    rw [e n _ continuous_const]
    exact (B_const ha _ _ _ _).trans (mul_one _)
  obtain ⟨ν,hν,hlim⟩ := compact_limit μ hμ _ hn
  refine ⟨ν,hν,?_⟩
  intro k
  apply hlim _ (pow_cont (by positivity))
  have hc := convergence ha 0 0 k
  rw [zero_add] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hnp
  rw [e n _ (pow_cont (by positivity))]
  have eq (l : ℕ) (hl : l ≤ n) :
      grid n k l = (node m n l).val^((k:ℝ)/m) := by
    have hx : (l:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hl)
    change _ = (min ((l:ℝ)/n) 1 ^ m)^((k:ℝ)/m)
    rw [min_eq_left hx,← Real.rpow_natCast_mul (by positivity),
      mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),Real.rpow_natCast]
    rfl
  exact le_antisymm (B_mono ha _ _ _ (fun l hl => (eq l hl).le))
    (B_mono ha _ _ _ (fun l hl => (eq l hl).ge))

lemma grids {V : ℝ → ℝ} (h : Admissible V) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ μ : Measure U, IsFiniteMeasure μ ∧ ∀ k : ℕ,
      (∫ x, x.val^((k:ℝ)/((n:ℝ)+1)) ∂μ) = V (a+(k:ℝ)/((n:ℝ)+1)) := by
  have hA := of_admissible h ha (by positivity : 0 < ((n:ℝ)+1)⁻¹)
  obtain ⟨μ,hm,he⟩ := grid_exact hA (n+1) (Nat.succ_pos _)
  refine ⟨μ,hm,fun k => ?_⟩
  simpa only [tab_zero,Nat.cast_add,Nat.cast_one,div_eq_mul_inv] using he k

lemma between {μ : Measure U} [IsFiniteMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ y : U, y.val^t ∂μ) ≤ ∫ y : U, y.val^s ∂μ := by
  refine integral_mono (intU (pow_cont (hs.trans hst))) (intU (pow_cont hs)) ?_
  intro y
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp y.property.1 y.property.2 hst
    (fun _ ht => hs.antisymm' (hst.trans ht.le))

lemma all_moments {V : ℝ → ℝ} (h : Admissible V) {a : ℝ} (ha : 0 < a) :
    ∃ ν : Measure U, IsFiniteMeasure ν ∧ (∫ _ : U, (1 : ℝ) ∂ν) = V a ∧
      ∀ t : ℝ, 0 < t → (∫ y : U, y.val^t ∂ν) = V (a+t) := by
  choose μ hm he using grids h ha
  have h0 (n : ℕ) : (∫ _ : U, (1:ℝ) ∂μ n) = V a := by simpa using he n 0
  obtain ⟨ν,hν,hw⟩ := compact_limit μ hm _ h0
  refine ⟨ν,hν,hw _ continuous_const _ (by simp_rw [h0]; exact tendsto_const_nhds),?_⟩
  intro t ht
  apply hw _ (pow_cont ht.le)
  let D (n : ℕ) := (n:ℝ)+1
  let k (n : ℕ) := ⌊t*D n⌋₊
  let l (n : ℕ) := (k n : ℝ)/D n
  let r (n : ℕ) := ((k n + 1:ℕ):ℝ)/D n
  have hd (n : ℕ) : 0 < D n := by unfold D; positivity
  have hlo (n : ℕ) : l n ≤ t := (div_le_iff₀ (hd n)).mpr
    (Nat.floor_le (mul_nonneg ht.le (hd n).le))
  have hhi (n : ℕ) : t ≤ r n := by
    rw [show r n = _ from rfl,(le_div_iff₀ (hd n)),Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have eq (n : ℕ) : r n = l n + 1/D n := by
    unfold r l
    rw [Nat.cast_succ,add_div]
  have hz : Tendsto (fun n => 1 / D n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hl : Tendsto l atTop (𝓝 t) := by
    have ht0 := (tendsto_const_nhds (x := t)).sub hz
    rw [sub_zero] at ht0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 tendsto_const_nhds ?_ hlo
    intro n
    linarith [eq n,hhi n]
  have hr : Tendsto r atTop (𝓝 t) := by
    have ht0 := hl.add hz
    rw [add_zero] at ht0
    exact ht0.congr (fun n => (eq n).symm)
  have hv : ContinuousAt V (a+t) := by
    simpa only [iteratedDeriv_zero] using (h.2 0 (a+t) (by positivity)).1.continuousAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hv.tendsto.comp (tendsto_const_nhds.add hr)) (hv.tendsto.comp (tendsto_const_nhds.add hl))
    ?_ ?_
  · intro n
    change V (a+r n) ≤ _
    rw [show V (a+r n) = _ from (he n (k n+1)).symm]
    exact between ht.le (hhi n)
  · intro n
    change _ ≤ V (a+l n)
    rw [show V (a+l n) = _ from (he n (k n)).symm]
    exact between (div_nonneg (Nat.cast_nonneg _) (hd n).le) (hlo n)

/-- For every positive exponent the kernel vanishes at zero and is bounded
    by one elsewhere.  Letting the exponent go to zero rules out lost mass. -/
lemma no_zero {V : ℝ → ℝ} (h : Admissible V) {a : ℝ} (ha : 0 < a)
    {ν : Measure U} [IsFiniteMeasure ν] (hm : (∫ _ : U, (1:ℝ) ∂ν) = V a)
    (he : ∀ t : ℝ, 0 < t → (∫ y : U, y.val^t ∂ν) = V (a+t)) :
    ∀ᵐ y ∂ν, 0 < y.val := by
  let S : Set U := {y | 0 < y.val}
  let f : U → ℝ := S.indicator (fun _ => 1)
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_subtype_coe
  have hf : Integrable f ν := (integrable_const _).indicator hs
  have hle (t : ℝ) (ht : 0 < t) : V (a+t) ≤ ∫ y, f y ∂ν := by
    rw [← he t ht]
    refine integral_mono (intU (pow_cont ht.le)) hf ?_
    intro y
    change y.val ^ t ≤ f y
    by_cases hy : y ∈ S
    · rw [show f y = 1 from Set.indicator_of_mem hy _]
      exact Real.rpow_le_one y.property.1 y.property.2 ht.le
    · have hz : y.val = 0 := le_antisymm (not_lt.mp hy) y.property.1
      rw [show f y = 0 from Set.indicator_of_notMem hy _,hz,Real.zero_rpow ht.ne']
  have hv : ContinuousAt V a := by
    simpa only [iteratedDeriv_zero] using (h.2 0 a ha).1.continuousAt
  have hb : V a ≤ ∫ y, f y ∂ν := by
    have hlim : Tendsto (fun t : ℝ => a+t) (𝓝[>] 0) (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    exact le_of_tendsto (hv.tendsto.comp hlim) (eventually_mem_nhdsWithin.mono hle)
  have hn : 0 ≤ (fun y => 1 - f y) := by
    intro y
    change 0 ≤ 1 - f y
    by_cases hy : y ∈ S <;> simp [f,hy]
  have hi : Integrable (fun y => 1 - f y) ν := (integrable_const _).sub hf
  have hz : (∫ y, 1 - f y ∂ν) = 0 := by
    apply le_antisymm _ (integral_nonneg hn)
    rw [integral_sub (integrable_const _) hf,hm]
    exact sub_nonpos.mpr hb
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with y hy
  by_contra h0
  have hnot : y ∉ S := h0
  have hh : 1 - f y = 0 := hy
  simp [f,hnot] at hh

end M200Aux

open M200Aux in
theorem verifiedM200 : M200 := by
  intro V h a ha
  obtain ⟨ν,hν,hm,he⟩ := all_moments h ha
  refine ⟨ν.map (fun y => y.val),?_,?_,?_⟩
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,Set.preimage_univ]
    rw [integral_const,smul_eq_mul,mul_one,Measure.real_def] at hm
    rw [← hm,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioc.compl]
    exact ae_iff.mp ((no_zero h ha hm he).mono fun y hy => ⟨hy,y.property.2⟩)
  · intro t ht
    rw [integral_map measurable_subtype_coe.aemeasurable
      (Real.continuous_rpow_const ht.le).aestronglyMeasurable]
    exact (he t ht).symm

end Sphere.Proofs
