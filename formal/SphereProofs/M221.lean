import SphereTasks.Part2
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M221Aux

variable {S T : Type} [MetricSpace S] [MetricSpace T] {I : Set S} {K : Set T}
    {A : S → T → ℝ}

/-- The values that survive every finite test of the column strategy. -/
def tests (I : Set S) (K : Set T) (A : S → T → ℝ) (c : ℝ) : Prop :=
  ∀ (k : ℕ) (s : Fin k → I) (p : Fin k → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    ∃ y ∈ K, c ≤ ∑ i, p i * A (s i) y

lemma weighted {k : ℕ} {p f : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {c : ℝ} (h : ∀ i, c ≤ f i) : c ≤ ∑ i, p i * f i := by
  calc
    c = (∑ i, p i) * c := by rw [hs,one_mul]
    _ = ∑ i, p i * c := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

lemma bounded (hi : IsCompact I) (hI : I.Nonempty) (hk : IsCompact K) (hK : K.Nonempty)
    (ha : ∀ s, Continuous (A s)) (hb : ∀ y, Continuous (fun s => A s y)) :
    {c | tests I K A c}.Nonempty ∧ BddAbove {c | tests I K A c} := by
  obtain ⟨s₀,hs₀⟩ := hI
  obtain ⟨y₀,hy₀⟩ := hK
  obtain ⟨s,_,hmin⟩ := hi.exists_isMinOn ⟨s₀,hs₀⟩ (hb y₀).continuousOn
  obtain ⟨y,_,hmax⟩ := hk.exists_isMaxOn ⟨y₀,hy₀⟩ (ha s₀).continuousOn
  constructor
  · refine ⟨A s y₀,?_⟩
    intro k z p hp hsum
    exact ⟨y₀, hy₀, weighted hp hsum (fun i => hmin (z i).property)⟩
  · refine ⟨A s₀ y,?_⟩
    intro c hc
    obtain ⟨y',hy',hle⟩ := hc 1 (fun _ => ⟨s₀,hs₀⟩) (fun _ => 1) (by simp) (by simp)
    exact (show c ≤ A s₀ y' by simpa using hle).trans (hmax hy')

omit [MetricSpace S] [MetricSpace T] in
/-- A pair of finite strategies can be averaged in either order. -/
lemma cross {k m : ℕ} {p : Fin k → ℝ} {q : Fin m → ℝ} {s : Fin k → I} {y : Fin m → K}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ j, 0 ≤ q j) (hq' : ∑ j, q j = 1)
    {c : ℝ} (h : ∀ z ∈ I, c ≤ ∑ j, q j * A z (y j)) :
    ∃ z ∈ K, c ≤ ∑ i, p i * A (s i) z := by
  have h1 : c ≤ ∑ j, q j * ∑ i, p i * A (s i) (y j) := by
    calc
      c ≤ ∑ i, p i * ∑ j, q j * A (s i) (y j) := weighted hp hs fun i => h _ (s i).property
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  by_contra! hn
  have h2 : ∃ j, 0 < q j := by
    by_contra! hz
    have he := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hz j)
    rw [hq'] at he
    norm_num at he
  obtain ⟨j,hj⟩ := h2
  have hlt : (∑ j, q j * ∑ i, p i * A (s i) (y j)) < ∑ j, q j * c :=
    Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hn _ (y a).property).le (hq a))
      ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (hn _ (y j).property) hj⟩
  rw [← Finset.sum_mul,hq',one_mul] at hlt
  exact h1.not_gt hlt

lemma finite_value (hi : IsCompact I) (hI : I.Nonempty) (hk : IsCompact K) (hK : K.Nonempty)
    (ha : ∀ s, Continuous (A s)) (hb : ∀ y, Continuous (fun s => A s y)) :
    ∃ v : ℝ, tests I K A v ∧ tests K I (fun y s => -A s y) (-v) := by
  let C := {c | tests I K A c}
  obtain ⟨hne,hbdd⟩ := bounded hi hI hk hK ha hb
  refine ⟨sSup C,?_,?_⟩
  · intro k s p hp hs
    have hcont : Continuous (fun y => ∑ i, p i * A (s i) y) := by fun_prop
    obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hK hcont.continuousOn
    refine ⟨y,hy,csSup_le hne ?_⟩
    intro c hc
    obtain ⟨z,hz,hcz⟩ := hc k s p hp hs
    exact hcz.trans (hmax hz)
  · intro m y q hq hq'
    have hcont : Continuous (fun z => ∑ j, q j * A z (y j)) := by fun_prop
    obtain ⟨z,hz,hmin⟩ := hi.exists_isMinOn hI hcont.continuousOn
    refine ⟨z,hz,?_⟩
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
    apply le_csSup hbdd
    intro k s p hp hs
    exact cross (A := A) (y := y) (s := s) hp hs hq hq' (fun _ h => hmin h)

variable [MeasurableSpace S] [MeasurableSpace T] [BorelSpace S] [BorelSpace T]
    [SecondCountableTopology S] [SecondCountableTopology T]

/-- Cross the two strategies, even when they come from different saddle pairs. -/
lemma weak_dual (hi : IsCompact I) (hk : IsCompact K)
    (ha : Continuous (Function.uncurry A)) {u v : ℝ} {σ : Measure S} {π : Measure T}
    (hσ : ProbOn I σ) (hπ : ProbOn K π)
    (hup : ∀ y ∈ K, (∫ s, A s y ∂σ) ≤ v)
    (hlo : ∀ s ∈ I, u ≤ ∫ y, A s y ∂π) : u ≤ v := by
  let _ : IsProbabilityMeasure σ := ⟨hσ.1⟩
  let _ : IsProbabilityMeasure π := ⟨hπ.1⟩
  have hs : ∀ᵐ s ∂σ, s ∈ I := ae_iff.mpr hσ.2
  have hy : ∀ᵐ y ∂π, y ∈ K := ae_iff.mpr hπ.2
  have hint : Integrable (Function.uncurry A) (σ.prod π) := by
    have h := ha.continuousOn.integrableOn_compact (μ := σ.prod π) (hi.prod hk)
    unfold IntegrableOn at h
    rw [← Measure.prod_restrict,Measure.restrict_eq_self_of_ae_mem hs,
      Measure.restrict_eq_self_of_ae_mem hy] at h
    exact h
  calc
    u = ∫ _ : S, u ∂σ := by simp
    _ ≤ ∫ s, ∫ y, A s y ∂π ∂σ :=
      integral_mono_ae (integrable_const _) hint.integral_prod_left (hs.mono hlo)
    _ = ∫ y, ∫ s, A s y ∂σ ∂π := integral_integral_swap hint
    _ ≤ ∫ _ : T, v ∂π :=
      integral_mono_ae hint.integral_prod_right (integrable_const _) (hy.mono hup)
    _ = v := by simp

lemma saddle (hM217 : M217) (hi : IsCompact I) (hI : I.Nonempty)
    (hk : IsCompact K) (hK : K.Nonempty) (h : Continuous (Function.uncurry A)) :
    ∃! v : ℝ,
    (∃ σ : Measure S, ProbOn I σ ∧ ∀ y ∈ K, (∫ s, A s y ∂σ) ≤ v) ∧
    (∃ π : Measure T, ProbOn K π ∧ ∀ s ∈ I, v ≤ ∫ y, A s y ∂π) := by
  have ha (s : S) : Continuous (A s) :=
    h.comp (show Continuous (fun y : T => (s,y)) from continuous_const.prodMk continuous_id)
  have hb (y : T) : Continuous (fun s => A s y) :=
    h.comp (show Continuous (fun s : S => (s,y)) from continuous_id.prodMk continuous_const)
  obtain ⟨v,ht,hu⟩ := finite_value hi hI hk hK ha hb
  obtain ⟨π,hπ,hlo⟩ := (hM217 T K I (fun s : I => A s) v hk hK (fun s => ha s)).mpr ht
  obtain ⟨σ,hσ,hup⟩ := (hM217 S I K (fun (y : K) s => -A s y) (-v)
    hi hI (fun y => (hb y).neg)).mpr hu
  have htop (y : T) (hy : y ∈ K) : (∫ s, A s y ∂σ) ≤ v := by
    simpa only [integral_neg,neg_le_neg_iff] using hup ⟨y,hy⟩
  have hbot (s : S) (hs : s ∈ I) : v ≤ ∫ y, A s y ∂π := hlo ⟨s,hs⟩
  refine ⟨v,⟨⟨σ,hσ,htop⟩,π,hπ,hbot⟩,?_⟩
  rintro u ⟨⟨σ',hσ',hup'⟩,π',hπ',hlo'⟩
  exact le_antisymm (weak_dual hi hk h hσ hπ' htop hlo') (weak_dual hi hk h hσ' hπ hup' hbot)

end M221Aux

open M221Aux

theorem verifiedM221 (hM217 : M217) : M221 := by
  intro n X K a b _ hK _ hab
  let _ : MeasurableSpace (Points n) := borel (Points n)
  let _ : BorelSpace (Points n) := ⟨rfl⟩
  let A (s : ℝ) (Y : Points n) := Real.exp (-s) * gap X Y s
  have h : Continuous (Function.uncurry A) := by
    unfold Function.uncurry A gap Energy dot expPot
    fun_prop
  simpa only [Game,A,integral_const_mul] using
    saddle hM217 isCompact_Icc (Set.nonempty_Icc.mpr hab.le) hK.1 hK.2.1 h

end Sphere.Proofs
