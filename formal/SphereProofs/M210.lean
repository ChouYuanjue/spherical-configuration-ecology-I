import SphereTasks.Part2
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

namespace Sphere.Proofs
open Sphere.Tasks

namespace M210Aux

variable {n : ℕ} {μ : Measure ℝ} {X : Points n}

lemma finite_mass (hμ : PosMeasure μ) : IsFiniteMeasure μ := by
  have hi : Integrable (fun _ => (1 : ℝ)) μ := by
    simpa [expPot] using hμ.2.2 0 zero_lt_one
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

/-- All missing support points are covered by a countable family of null opens. -/
lemma supported (hμ : PosMeasure μ) : ∀ᵐ x ∂μ, x ∈ SupportPos μ := by
  obtain ⟨B,hct,_,hB⟩ := TopologicalSpace.exists_countable_basis ℝ
  let N := {U ∈ B | μ U = 0}
  have hnull : μ (⋃ U ∈ N, U) = 0 :=
    (measure_biUnion_null_iff (hct.mono (show N ⊆ B from fun _ h => h.1))).mpr fun _ h => h.2
  have hpos : ∀ᵐ x ∂μ, 0 < x := by
    rw [ae_iff]
    simpa only [not_lt,Set.Iic] using hμ.2.1
  have hout : ∀ᵐ x ∂μ, x ∉ ⋃ U ∈ N, U := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hnull
  filter_upwards [hpos,hout] with x hx ho
  refine ⟨hx,?_⟩
  intro r hr hz
  obtain ⟨U,hU,hxU,hs⟩ :=
    hB.exists_subset_of_mem_open (Metric.mem_ball_self hr) Metric.isOpen_ball
  exact ho (Set.mem_iUnion₂.mpr ⟨U,⟨hU,measure_mono_null hs hz⟩,hxU⟩)

lemma enumerate {m : ℕ} (hμ : PosMeasure μ) (h : ¬ AtLeastNodes μ (m+1)) :
    ∃ k : ℕ, ∃ a : Fin k → ℝ, 0 < k ∧ k ≤ m ∧ (AtLeastNodes μ m → k = m) ∧
      Function.Injective a ∧ (∀ i, a i ∈ SupportPos μ) ∧ ∀ᵐ x ∂μ, x ∈ Set.range a := by
  classical
  let k := Nat.findGreatest (AtLeastNodes μ) m
  have hk : k ≤ m := Nat.findGreatest_le m
  have hz : AtLeastNodes μ 0 :=
    ⟨fun _ => 1,Function.injective_of_subsingleton _,fun i => i.elim0⟩
  obtain ⟨a,ha,hs⟩ := Nat.findGreatest_spec (Nat.zero_le m) hz
  have hf : ∀ᵐ x ∂μ, x ∈ Set.range a := by
    filter_upwards [supported hμ] with x hx
    by_contra hne
    have hn : AtLeastNodes μ (k+1) := by
      refine ⟨Fin.cons x a,Fin.cons_injective_iff.mpr ⟨hne,ha⟩,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => exact hs i
    rcases hk.eq_or_lt with he|hl
    · exact h (he ▸ hn)
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hl hn
  have _ : (ae μ).NeBot := ae_neBot.mpr hμ.1
  obtain ⟨_,i,_⟩ := hf.exists
  exact ⟨k,a,Nat.zero_lt_of_lt i.isLt,hk,
    fun hm => hk.antisymm (Nat.le_findGreatest le_rfl hm),ha,hs,hf⟩

lemma atom_pos {k : ℕ} {a : Fin k → ℝ} [IsFiniteMeasure μ]
    (hs : ∀ i, a i ∈ SupportPos μ) (hf : ∀ᵐ x ∂μ, x ∈ Set.range a) (i : Fin k) :
    0 < μ.real {a i} := by
  let T := Set.range a \ {a i}
  have ht : T.Finite := (Set.finite_range a).subset Set.sdiff_subset
  have hn : a i ∈ Tᶜ := by simp [T]
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ht.isClosed.isOpen_compl.mem_nhds hn)
  apply ENNReal.toReal_pos _ (measure_ne_top μ _)
  intro hz
  apply (hs i).2 r hr
  refine le_bot_iff.mp ((measure_mono_ae ?_).trans hz.le)
  filter_upwards [hf] with x hx hball
  by_contra hnot
  exact hb hball ⟨hx,hnot⟩

lemma integrate_atoms {k : ℕ} {a : Fin k → ℝ} [IsFiniteMeasure μ]
    (ha : Function.Injective a) (hf : ∀ᵐ x ∂μ, x ∈ Set.range a) (f : ℝ → ℝ) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∑ i, μ.real {a i} * f (a i) := by
  classical
  let F (i : Fin k) := Set.indicator {a i} (fun _ => f (a i))
  have hi i : Integrable (F i) μ :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have he : f =ᵐ[μ] fun x => ∑ i, F i x := by
    filter_upwards [hf] with x hx
    obtain ⟨j,rfl⟩ := hx
    rw [Finset.sum_eq_single j]
    · simp [F]
    · intro l _ hne
      simp [F,ha.ne hne.symm]
    · simp
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_indicator_const _ (measurableSet_singleton _)

/-- Pass from the extended integral to ordinary energy whenever all observed
    edges have integrable kernels. Distinct vertices are not required here. -/
lemma extended (Y : Points n)
    (hi : ∀ i j, i < j → Integrable (fun s => expPot s ⟪Y i,Y j⟫) μ) :
    Extended μ Y = ENNReal.ofReal (Energy (dot (Laplace μ)) Y) := by
  let A (i : Fin n) := Finset.univ.filter (fun j => i < j)
  let F (i j : Fin n) (s : ℝ) := expPot s ⟪Y i,Y j⟫
  have h (i : Fin n) : Integrable (fun s => ∑ j ∈ A i, F i j s) μ :=
    integrable_finsetSum _ fun j hj => hi i j (Finset.mem_filter.mp hj).2
  have ht : Integrable (fun s => Energy (dot (expPot s)) Y) μ :=
    integrable_finsetSum _ fun i _ => h i
  have hnn : 0 ≤ᵐ[μ] fun s => Energy (dot (expPot s)) Y :=
    Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  unfold Extended
  rw [← ofReal_integral_eq_lintegral_ofReal ht hnn]
  congr 1
  change (∫ s, ∑ i, ∑ j ∈ A i, F i j s ∂μ) = _
  rw [integral_finsetSum _ (fun i _ => h i)]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finsetSum (A i) (f := F i) fun j hj => hi i _ (Finset.mem_filter.mp hj).2

lemma laplace_nn (μ : Measure ℝ) (Y : Points n) : 0 ≤ Energy (dot (Laplace μ)) Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => (Real.exp_pos _).le

def Keeps (μ : Measure ℝ) (X : Points n) (f : ℝ → ℝ) : Prop :=
  ∀ Y : Points n, UnitPoints Y →
    (Extended μ X ≤ Extended μ Y → Energy (dot f) X ≤ Energy (dot f) Y) ∧
    (Extended μ X < Extended μ Y → Energy (dot f) X < Energy (dot f) Y)

lemma compare {f : ℝ → ℝ} (hx : Extended μ X = ENNReal.ofReal (Energy (dot (Laplace μ)) X))
    (he : Energy (dot f) X = Energy (dot (Laplace μ)) X)
    (h : ∀ Y : Points n, UnitPoints Y →
      (Extended μ Y = ENNReal.ofReal (Energy (dot (Laplace μ)) Y) ∧
       Energy (dot (Laplace μ)) Y ≤ Energy (dot f) Y) ∨
      Energy (dot f) X < Energy (dot f) Y) : Keeps μ X f := by
  intro Y hY
  rcases h Y hY with ⟨hy,hle⟩|hlt
  · rw [hx,hy,he,ENNReal.ofReal_le_ofReal_iff (laplace_nn μ Y),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (laplace_nn μ X)]
    exact ⟨fun h' => h'.trans hle,fun h' => h'.trans_le hle⟩
  · exact ⟨fun _ => hlt.le,fun _ => hlt⟩

lemma remove_constant {f : ℝ → ℝ} {c : ℝ}
    (h : Keeps μ X (fun t => c + f t)) : Keeps μ X f := by
  let C := ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c
  have he (Y : Points n) :
      Energy (dot (fun t => c + f t)) Y = C + Energy (dot f) Y := by
    simp only [C,Energy,dot,Finset.sum_add_distrib]
  intro Y hY
  simpa only [he,add_le_add_iff_left,add_lt_add_iff_left] using h Y hY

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

/-- The cutoff only needs monotonicity beyond it: strictness already comes
    from comparing one cutoff edge to the entire energy of the target. -/
lemma majorant (hμ : PosMeasure μ)
    (hx : Extended μ X = ENNReal.ofReal (Energy (dot (Laplace μ)) X))
    {τ : ℝ} (ht : τ ≤ 1) (hi : Integrable (fun s => expPot s τ) μ)
    (hbig : τ < 1 → Energy (dot (Laplace μ)) X < Laplace μ τ)
    (U : ℝ → ℝ) (hU : ∀ t, 0 ≤ U t) (hm : Monotone U)
    (hc : Contact X (Laplace μ) U) (he : U τ = Laplace μ τ)
    (hstrict : ∀ t, t < τ → t ∉ InnerValues X → Laplace μ t < U t) :
    Keeps μ X U := by
  have hxe : Energy (dot U) X = Energy (dot (Laplace μ)) X :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      (hc _ ⟨i,j,(Finset.mem_filter.mp hj).2,rfl⟩).1
  apply compare hx hxe
  intro Y hY
  by_cases hmax : MaxLe Y τ
  · left
    constructor
    · apply extended
      intro i j hij
      rcases (hmax i j hij).eq_or_lt with h|h
      · rw [h]; exact hi
      · exact hμ.2.2 _ (h.trans_le ht)
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      change Laplace μ ⟪Y i,Y j⟫ ≤ U ⟪Y i,Y j⟫
      rcases (hmax i j (Finset.mem_filter.mp hj).2).eq_or_lt with h|h
      · rw [h,he]
      · by_cases hz : ⟪Y i,Y j⟫ ∈ InnerValues X
        · exact (hc _ hz).1.symm.le
        · exact (hstrict _ h hz).le
  · right
    unfold MaxLe at hmax
    push Not at hmax
    obtain ⟨i,j,hij,hlt⟩ := hmax
    have ht1 := hlt.trans_le (real_inner_le_one_of_norm_eq_one (hY i) (hY j))
    rw [hxe]
    exact (hbig ht1).trans_le (he.ge.trans ((hm hlt.le).trans (edge_le hU Y i j hij)))

end M210Aux

open M210Aux

theorem verifiedM210 (hM209 : M209) (hM203 : M203) : M210 := by
  intro n X μ h2 hX hμ
  have hx := ((hM203 n h2 μ hμ).2 X hX).1
  by_cases h : AtLeastNodes μ ((InnerValues X).ncard+1)
  · obtain ⟨τ,htX,ht,hi,hbig⟩ := cutoff hμ hX (Energy (dot (Laplace μ)) X)
    obtain ⟨w,a,c,hp,hc,hcontact,he,hstrict⟩ := hM209 n X μ τ h2 hX hμ htX ht hi h
    refine ⟨_,w,a,hp,le_rfl,fun _ => rfl,?_⟩
    apply remove_constant (c := c)
    refine majorant hμ hx ht hi hbig _ ?_ ?_ hcontact he hstrict
    · intro t
      exact add_nonneg hc.le (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hp.2.2 i).1.le (Real.exp_pos _).le)
    · intro t u htu
      refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htu (hp.2.2 i).2.le)) (hp.2.2 i).1.le
  · let _ : IsFiniteMeasure μ := finite_mass hμ
    obtain ⟨k,a,hk,hle,hke,ha,hs,hf⟩ := enumerate hμ h
    let w (i : Fin k) := μ.real {a i}
    refine ⟨k,w,a,⟨hk,ha,fun i => ⟨atom_pos hs hf i,(hs i).1⟩⟩,hle,hke,?_⟩
    have he : Laplace μ = mixture w a :=
      funext fun t => (integrate_atoms ha hf (fun s => expPot s t)).2
    change Keeps μ X (mixture w a)
    rw [← he]
    refine compare hx rfl fun Y _ => Or.inl ⟨extended _ ?_,le_rfl⟩
    exact fun i j _ => (integrate_atoms ha hf (fun s => expPot s ⟪Y i,Y j⟫)).1

end Sphere.Proofs
