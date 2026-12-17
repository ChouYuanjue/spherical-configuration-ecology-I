import SphereTasks.Part1A
import SphereTasks.Part1B
import SphereTasks.Part2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Filter MeasureTheory
open scoped ENat Topology RealInnerProductSpace ENNReal

namespace Sphere.Proofs
open Sphere.Tasks

namespace M212Aux

variable {n : ℕ} {μ : Measure ℝ} {X : Points n}

lemma inner_upper (hX : Configuration X) : MaxLt X 1 := by
  intro i j hij
  exact (inner_lt_one_iff_real_of_norm_eq_one (hX.2 i) (hX.2 j)).mpr (hX.1.ne hij.ne)

/-- If integrability fails at the boundary then Fatou forces arbitrarily high
    values even after all finitely many target edges have been passed. -/
lemma cutoff (hμ : PosMeasure μ) (hX : Configuration X) (C : ℝ) :
    ∃ τ : ℝ, MaxLt X τ ∧ τ ≤ 1 ∧ Integrable (fun s => expPot s τ) μ ∧
      (τ < 1 → C < Laplace μ τ) := by
  by_cases h : Integrable (fun s => expPot s 1) μ
  · exact ⟨1,inner_upper hX,le_rfl,h,fun hlt => False.elim ((lt_irrefl _) hlt)⟩
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), MaxLt X t := by
    unfold MaxLt
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (inner_upper hX i j hij))]
        with t ht _
      exact ht
    · exact Eventually.of_forall fun _ h' => False.elim (hij h')
  by_contra! hn
  apply h
  let F (t s : ℝ) := ENNReal.ofReal (expPot s t)
  have hf : ∀ t, Measurable (F t) := by
    intro t
    apply Measurable.ennreal_ofReal
    unfold expPot
    fun_prop
  refine ⟨(by unfold expPot; fun_prop : Continuous (fun s => expPot s 1)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr ?_⟩
  calc
    (∫⁻ s, F 1 s ∂μ) ≤ ∫⁻ s, liminf (fun t => F t s) (𝓝[<] 1) ∂μ := by
      refine lintegral_mono fun s => ?_
      have hc : Continuous (expPot s) := by unfold expPot; fun_prop
      exact (ENNReal.tendsto_ofReal ((hc.tendsto 1).mono_left nhdsWithin_le_nhds)).liminf_eq.ge
    _ ≤ liminf (fun t => ∫⁻ s, F t s ∂μ) (𝓝[<] 1) := lintegral_liminf_le hf
    _ ≤ ENNReal.ofReal C := by
      refine liminf_le_of_frequently_le ?_
      apply Eventually.frequently
      filter_upwards [hev,self_mem_nhdsWithin] with t ht ht1
      have hlt : t < 1 := ht1
      have hi := hμ.2.2 t hlt
      refine le_trans (ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm.le ?_
      exact ENNReal.ofReal_le_ofReal (hn t ht hlt.le hi).2
    _ < ∞ := ENNReal.ofReal_lt_top

lemma edge_le {U : ℝ → ℝ} (h : ∀ t, 0 ≤ U t)
    (Y : Points n) (i j : Fin n) (hij : i < j) :
    U ⟪Y i,Y j⟫ ≤ Energy (dot U) Y := by
  let A (l : Fin n) := Finset.univ.filter (fun j => l < j)
  calc
    U ⟪Y i,Y j⟫ ≤ ∑ k ∈ A i, U ⟪Y i,Y k⟫ :=
      Finset.single_le_sum (fun _ _ => h _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
    _ ≤ ∑ l, ∑ k ∈ A l, U ⟪Y l,Y k⟫ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => h _) (Finset.mem_univ i)


lemma strict_sum {A B : Fin n → Fin n → ℝ} (h : ∀ i j,i < j → A i j ≤ B i j)
    (he : ∃ i j,i < j ∧ A i j < B i j) :
    (∑ i,∑ j ∈ Finset.univ.filter (fun j => i < j), A i j) <
     ∑ i,∑ j ∈ Finset.univ.filter (fun j => i < j), B i j := by
  obtain ⟨i,j,hij,ht⟩ := he
  refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j hj =>
    h i j (Finset.mem_filter.mp hj).2) ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.sum_lt_sum (fun j hj => h i j (Finset.mem_filter.mp hj).2)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,ht⟩

lemma compare {τ : ℝ} (hmin : Minimum (dot (Laplace μ)) X)
    (hbig : τ < 1 → Energy (dot (Laplace μ)) X < Laplace μ τ)
    (U : ℝ → ℝ) (hU : ∀ t,0 ≤ U t) (hm : Monotone U)
    (hc : Contact X (Laplace μ) U) (he : U τ = Laplace μ τ)
    (hstrict : ∀ t,t < τ → t ∉ InnerValues X → Laplace μ t < U t)
    (Y : Points n) (hY : Configuration Y) :
    Energy (dot U) X < Energy (dot U) Y ∨
    (Energy (dot U) X = Energy (dot U) Y ∧ Minimum (dot (Laplace μ)) Y ∧
      InnerValues Y ⊆ InnerValues X) := by
  have hxe : Energy (dot U) X = Energy (dot (Laplace μ)) X :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      (hc _ ⟨i,j,(Finset.mem_filter.mp hj).2,rfl⟩).1
  rw [hxe]
  by_cases hmax : MaxLt Y τ
  · have hb (i j : Fin n) (hij : i < j) : Laplace μ ⟪Y i,Y j⟫ ≤ U ⟪Y i,Y j⟫ := by
      by_cases hy : ⟪Y i,Y j⟫ ∈ InnerValues X
      · exact (hc _ hy).1.symm.le
      · exact (hstrict _ (hmax i j hij) hy).le
    have hle : Energy (dot (Laplace μ)) Y ≤ Energy (dot U) Y :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hb i j (Finset.mem_filter.mp hj).2
    rcases ((hmin.2 Y hY).trans hle).lt_or_eq with ht|ht
    · exact Or.inl ht
    right
    refine ⟨ht,⟨hY,fun Z hz => hle.trans (ht.ge.trans (hmin.2 Z hz))⟩,?_⟩
    rintro t ⟨i,j,hij,rfl⟩
    by_contra hn
    have hs : Energy (dot (Laplace μ)) Y < Energy (dot U) Y :=
      strict_sum (A := fun i j => Laplace μ ⟪Y i,Y j⟫) (B := fun i j => U ⟪Y i,Y j⟫)
        hb ⟨i,j,hij,hstrict _ (hmax i j hij) hn⟩
    exact ht.not_lt ((hmin.2 Y hY).trans_lt hs)
  · left
    unfold MaxLt at hmax
    push Not at hmax
    obtain ⟨i,j,hij,ht⟩ := hmax
    exact (hbig (ht.trans_lt (inner_upper hY i j hij))).trans_le
      (he.ge.trans ((hm ht).trans (edge_le hU Y i j hij)))

lemma finite_shapes (hM101 : M101) {f : ℝ → ℝ}
    (he : ∀ Y : Points n, Minimum (dot f) Y → InnerValues Y ⊆ InnerValues X) :
    (shape '' {Y : Points n | Minimum (dot f) Y}).Finite := by
  classical
  have hf : (InnerValues X).Finite := by
    refine (Set.finite_range fun a : Fin n × Fin n => ⟪X a.1,X a.2⟫).subset ?_
    rintro t ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  let S := insert 1 (InnerValues X)
  let W := shape '' {Y : Points n | Minimum (dot f) Y}
  let _ : Fintype ↥S := (hf.insert 1).fintype
  have hrep (w : W) : ∃ Y,Minimum (dot f) Y ∧ shape Y = w.val := w.property
  choose Y hy hY using hrep
  have hmem (w : W) (i j : Fin n) : ⟪Y w i,Y w j⟫ ∈ S := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact Set.mem_insert_of_mem _ (he _ (hy w) ⟨i,j,h,rfl⟩)
    · rw [real_inner_self_eq_norm_sq,(hy w).1.2 i,one_pow]
      exact Set.mem_insert _ _
    · rw [real_inner_comm]
      exact Set.mem_insert_of_mem _ (he _ (hy w) ⟨j,i,h,rfl⟩)
  let d (w : W) (p : Fin n × Fin n) : S := ⟨_,hmem w p.1 p.2⟩
  have hi : Function.Injective d := by
    intro a b h
    apply Subtype.ext
    rw [← hY,← hY]
    exact (hM101 _ _ _).1.mpr ⟨Equiv.refl _,fun i j =>
      congrArg Subtype.val (congrFun h (i,j))⟩
  have : Finite ↥W := Finite.of_injective d hi
  exact Set.finite_def.mpr ⟨Fintype.ofFinite ↥W⟩

lemma laplace_smooth (hM202 : M202) (hμ : PosMeasure μ) :
    ContDiffOn ℝ 2 (Laplace μ) (Set.Iio 1) := by
  have h (m : ℕ) : DifferentiableOn ℝ (iteratedDeriv m (Laplace μ)) (Set.Iio 1) :=
    fun x hx => (hM202 μ hμ m x hx).1.differentiableWithinAt
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := (h 2).continuousOn
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h₀ h₁ h₂
  rw [show (2 : WithTop ℕ∞) = 1+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
  refine ⟨h₀,by simp,?_⟩
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio,
    contDiffOn_zero]
  exact ⟨h₁,by simp,h₂⟩

lemma hessian (hM126 : M126) (hM129 : M129) (hM202 : M202)
    {Y : Points n} {f : ℝ → ℝ} {c : ℝ}
    (hμ : PosMeasure μ) (hy : Minimum (dot (Laplace μ)) Y) (hr : FullRank Y)
    (hs : InnerValues Y ⊆ InnerValues X) (hc : Contact X (Laplace μ) (fun t => c + f t)) :
    Nondegenerate f Y := by
  intro v hv hn
  have h₀ := (hM126 n (Laplace μ) Y (laplace_smooth hM202 hμ) hy).2.1 v hv
  have hz := mt (hM129 n Y v hy.1 hr hv).mp hn
  push Not at hz
  obtain ⟨i,j,hij,he⟩ := hz
  let term (g : ℝ → ℝ) (i j : Fin n) :=
    iteratedDeriv 2 g ⟪Y i,Y j⟫ * (edgeD Y v i j)^2 +
    deriv g ⟪Y i,Y j⟫ * (2 * ⟪v i,v j⟫ - ⟪Y i,Y j⟫ * (‖v i‖^2 + ‖v j‖^2))
  have h (i j : Fin n) (hij : i < j) :
      term (Laplace μ) i j ≤ term f i j ∧
      (edgeD Y v i j ≠ 0 → term (Laplace μ) i j < term f i j) := by
    obtain ⟨_,hd,hdd⟩ := hc _ (hs ⟨i,j,hij,rfl⟩)
    rw [deriv_const_add] at hd
    rw [iteratedDeriv_const_add (by decide : 0 < 2)] at hdd
    unfold term
    rw [hd]
    exact ⟨add_le_add_left (mul_le_mul_of_nonneg_right hdd.le (sq_nonneg _)) _,
      fun he => add_lt_add_left (mul_lt_mul_of_pos_right hdd (sq_pos_of_ne_zero he)) _⟩
  exact h₀.trans_lt (strict_sum (A := term (Laplace μ)) (B := term f)
    (fun i j hij => (h i j hij).1) ⟨i,j,hij,(h i j hij).2 he⟩)

end M212Aux

open M212Aux

theorem verifiedM212 (hM209 : M209) (hM203 : M203) (hM126 : M126) (hM129 : M129)
    (hM101 : M101) (hM201 : M201) (hM202 : M202) : M212 := by
  intro n X μ h2 hX hμ hmin hnodes hfull
  have hclosed := (hM203 n h2 μ hμ).2
  have htarget := (hclosed X hX).2.mp hmin
  obtain ⟨τ,htX,ht,hi,hbig⟩ := cutoff hμ hX (Energy (dot (Laplace μ)) X)
  obtain ⟨w,a,c,hp,hc,hcontact,he,hstrict⟩ := hM209 n X μ τ h2 hX hμ htX ht hi hnodes
  let f := mixture w a
  let U (t : ℝ) := c + f t
  have hU (t : ℝ) : 0 ≤ U t :=
    add_nonneg hc.le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp.2.2 i).1.le (Real.exp_pos _).le)
  have hm : Monotone U := by
    intro t u htu
    refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htu (hp.2.2 i).2.le)) (hp.2.2 i).1.le
  let C := ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c
  have hE (Y : Points n) : Energy (dot U) Y = C + Energy (dot f) Y := by
    simp only [U,C,Energy,dot,Finset.sum_add_distrib]
  have hcompare (Y : Points n) (hy : Configuration Y) :
      Energy (dot f) X < Energy (dot f) Y ∨
      (Energy (dot f) X = Energy (dot f) Y ∧ Minimum (dot (Laplace μ)) Y ∧
        InnerValues Y ⊆ InnerValues X) := by
    simpa only [hE,add_lt_add_iff_left,add_right_inj] using
      M212Aux.compare htarget hbig U hU hm hcontact he hstrict Y hy
  have hall (Y : Points n) (hy : Minimum (dot f) Y) :
      Minimum (dot (Laplace μ)) Y ∧ InnerValues Y ⊆ InnerValues X :=
    ((hcompare Y hy.1).resolve_left (not_lt.mpr (hy.2 X hX))).2
  refine ⟨w,a,hp,⟨hX,fun Y hy => ?_⟩,finite_shapes hM101 (X := X)
    (fun Y hy => (hall Y hy).2),fun Y hy => ?_⟩
  · rcases hcompare Y hy with h|h
    · exact h.le
    · exact h.1.le
  · obtain ⟨hmo,hsub⟩ := hall Y hy
    have ho := (hclosed Y hy.1).2.mpr hmo
    exact ⟨ho,hsub,hessian hM126 hM129 hM202 hμ hmo (hfull Y ho).2 hsub hcontact⟩

end Sphere.Proofs
