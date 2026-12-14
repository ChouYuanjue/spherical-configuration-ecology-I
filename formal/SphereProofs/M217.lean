import SphereTasks.Part2
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Convex.Cone.InnerDual

open MeasureTheory Set Finset
open scoped BigOperators

namespace M217Proof

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

noncomputable def mix (μ ν : ProbabilityMeasure X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ProbabilityMeasure X := by
  let m : Measure X := ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)
  have hm : IsProbabilityMeasure m := by
    apply isProbabilityMeasure_iff.mpr
    simp only [m, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab]
    simp
  exact ⟨m, hm⟩

lemma mix_integral (μ ν : ProbabilityMeasure X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (f : C(X, ℝ)) :
    ∫ x, f x ∂(mix μ ν a b ha hb hab : Measure X) =
      a * (∫ x, f x ∂(μ : Measure X)) + b * (∫ x, f x ∂(ν : Measure X)) := by
  have hμ : Integrable (fun x => f x) (μ : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hν : Integrable (fun x => f x) (ν : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ x, f x ∂(ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)) = _
  rw [integral_add_measure (hμ.smul_measure (by simp)) (hν.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

lemma finite_feasible {k : ℕ} (f : Fin k → C(X, ℝ)) (c : ℝ) (x₀ : X)
    (h : ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∃ x : X, c ≤ ∑ i, p i * f i x) :
    ∃ μ : ProbabilityMeasure X, ∀ i, c ≤ ∫ x, f i x ∂(μ : Measure X) := by
  classical
  let eval : ProbabilityMeasure X → (Fin k → ℝ) :=
    fun μ i => (∫ x, f i x ∂(μ : Measure X)) - c
  let S := Set.range eval
  have hcont : Continuous eval := by
    apply continuous_pi
    intro i
    exact (ProbabilityMeasure.continuous_integral_continuousMap (f i)).sub continuous_const
  have hcompact : IsCompact S := isCompact_range hcont
  have hconv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    rcases hu with ⟨μ, rfl⟩
    rcases hv with ⟨ν, rfl⟩
    refine ⟨mix μ ν a b ha hb hab, ?_⟩
    funext i
    simp only [eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mix_integral]
    have hh := congrArg (fun t : ℝ => t * c) hab
    nlinarith [hh]
  by_contra hno
  have hdis : Disjoint S (ProperCone.positive ℝ (Fin k → ℝ) : Set (Fin k → ℝ)) := by
    apply Set.disjoint_left.mpr
    intro v hv hp
    rcases hv with ⟨μ, rfl⟩
    apply hno
    refine ⟨μ, ?_⟩
    intro i
    have := (ProperCone.mem_positive.mp hp) i
    change 0 ≤ (∫ x, f i x ∂(μ : Measure X)) - c at this
    linarith
  obtain ⟨L, hLpos, hLneg⟩ := (ProperCone.positive ℝ (Fin k → ℝ)).hyperplane_separation hconv hcompact hdis
  let q : Fin k → ℝ := fun i => L (Pi.single i 1)
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    apply hLpos
    rw [ProperCone.mem_positive]
    exact Pi.single_nonneg.mpr (by norm_num)
  have hLsum (v : Fin k → ℝ) : L v = ∑ i, q i * v i := by
    have hv : (∑ i, Pi.single i (v i)) = v := by
      funext i
      simpa only [Finset.sum_apply] using Fintype.sum_pi_single i v
    rw [← hv, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have heq : Pi.single i (v i) = (v i) • Pi.single i (1 : ℝ) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hji : i = j <;> simp [Pi.single_apply, hji]
    rw [heq, map_smul]
    simp [q, mul_comm]
  let μ₀ : ProbabilityMeasure X := ⟨Measure.dirac x₀, inferInstance⟩
  have hneg : L (eval μ₀) < 0 := hLneg _ ⟨μ₀, rfl⟩
  have hqsum : 0 < ∑ i, q i := by
    have hn : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun i _ => hq i)
    by_contra hh
    have hz : ∑ i, q i = 0 := by linarith
    have hz' : ∀ i, q i = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq i)).mp hz i (Finset.mem_univ i)
    rw [hLsum] at hneg
    simp [hz'] at hneg
  let p : Fin k → ℝ := fun i => q i / ∑ j, q j
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hq i) (le_of_lt hqsum)
  have hpsum : ∑ i, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self (ne_of_gt hqsum)
  obtain ⟨x, hx⟩ := h p hp hpsum
  let μx : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
  have hn := hLneg _ ⟨μx, rfl⟩
  rw [hLsum] at hn
  have heval : ∀ i, eval μx i = f i x - c := by
    intro i
    simp [eval, μx, integral_dirac]
  simp_rw [heval] at hn
  have hx' : c * (∑ i, q i) ≤ ∑ i, q i * f i x := by
    have := (le_div_iff₀ hqsum).mp (by simpa [p, ← Finset.sum_div, div_mul_eq_mul_div] using hx)
    simpa using this
  have : (∑ i, q i * (f i x - c)) = (∑ i, q i * f i x) - c * (∑ i, q i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  linarith

lemma all_feasible {ι : Type*} (f : ι → C(X, ℝ)) (c : ℝ) (x₀ : X)
    (h : ∀ (k : ℕ) (j : Fin k → ι) (p : Fin k → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∃ x : X, c ≤ ∑ i, p i * f (j i) x) :
    ∃ μ : ProbabilityMeasure X, ∀ i, c ≤ ∫ x, f i x ∂(μ : Measure X) := by
  classical
  let T : ι → Set (ProbabilityMeasure X) := fun i =>
    {μ | c ≤ ∫ x, f i x ∂(μ : Measure X)}
  have hc : ∀ i, IsClosed (T i) := by
    intro i
    exact isClosed_le continuous_const (ProbabilityMeasure.continuous_integral_continuousMap (f i))
  have hf : ∀ s : Finset ι, (⋂ i ∈ s, T i).Nonempty := by
    intro s
    let j : Fin s.card → ι := fun i => (s.equivFin.symm i).val
    obtain ⟨μ, hμ⟩ := finite_feasible (fun i => f (j i)) c x₀ (h s.card j)
    refine ⟨μ, ?_⟩
    simp only [mem_iInter]
    intro i hi
    have hi' : j (s.equivFin ⟨i, hi⟩) = i := by simp [j]
    simpa [T, hi'] using hμ (s.equivFin ⟨i, hi⟩)
  obtain ⟨μ, hμ⟩ := CompactSpace.iInter_nonempty hc hf
  exact ⟨μ, by simpa [T] using hμ⟩

end M217Proof

theorem Sphere.Proofs.verifiedM217 : Sphere.Tasks.M217 := by
  classical
  intro Z _ _ _ K ι A c hK hne hA
  constructor
  · rintro ⟨π, ⟨hprob, hsupp⟩, hπ⟩ k j p hp hpsum
    letI : IsProbabilityMeasure π := isProbabilityMeasure_iff.mpr hprob
    have hae : ∀ᵐ z ∂π, z ∈ K := by
      apply ae_iff.mpr
      change π Kᶜ = 0
      exact hsupp
    have hrestrict : π.restrict K = π := Measure.restrict_eq_self_of_ae_mem hae
    have hAi : ∀ i, Integrable (A i) π := by
      intro i
      have h := (hA i).continuousOn.integrableOn_compact (μ := π) hK
      simpa [IntegrableOn, hrestrict] using h
    let g : Z → ℝ := fun z => ∑ i, p i * A (j i) z
    have hg : Continuous g := by
      unfold g
      fun_prop
    obtain ⟨z, hz, hzmax⟩ := hK.exists_isMaxOn hne hg.continuousOn
    refine ⟨z, hz, ?_⟩
    have hgi : Integrable g π := by
      have h := hg.continuousOn.integrableOn_compact (μ := π) hK
      simpa [IntegrableOn, hrestrict] using h
    have hint : (∫ x, g x ∂π) ≤ g z := by
      have h := integral_mono_ae hgi (integrable_const (g z)) (hae.mono fun x hx => hzmax hx)
      simpa using h
    have hsum : c ≤ ∫ x, g x ∂π := by
      have hh : ∑ i, p i * c ≤ ∑ i, p i * (∫ x, A (j i) x ∂π) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hπ (j i)) (hp i)
      have hleft : (∑ i, p i * c) = c := by rw [← Finset.sum_mul, hpsum, one_mul]
      have hright : (∫ x, g x ∂π) = ∑ i, p i * (∫ x, A (j i) x ∂π) := by
        unfold g
        rw [integral_finsetSum]
        · simp only [integral_const_mul]
        · intro i hi
          exact (hAi (j i)).const_mul (p i)
      linarith
    exact le_trans hsum hint
  · intro h
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let f : ι → C(K, ℝ) := fun i => ⟨fun z => A i z.1, (hA i).comp continuous_subtype_val⟩
    obtain ⟨z₀, hz₀⟩ := hne
    have hh : ∀ (k : ℕ) (j : Fin k → ι) (p : Fin k → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∃ x : K, c ≤ ∑ i, p i * f (j i) x := by
      intro k j p hp hpsum
      obtain ⟨z, hz, hzv⟩ := h k j p hp hpsum
      exact ⟨⟨z, hz⟩, hzv⟩
    obtain ⟨μ, hμ⟩ := M217Proof.all_feasible f c ⟨z₀, hz₀⟩ hh
    let π : Measure Z := Measure.map Subtype.val (μ : Measure K)
    have hval : Measurable (Subtype.val : K → Z) := continuous_subtype_val.measurable
    refine ⟨π, ⟨?_, ?_⟩, ?_⟩
    · simp [π, Measure.map_apply hval]
    · change (Measure.map Subtype.val (μ : Measure K)) Kᶜ = 0
      rw [Measure.map_apply hval hK.isClosed.measurableSet.compl]
      simp
    · intro i
      have heq : (∫ z, A i z ∂π) = ∫ z : K, f i z ∂(μ : Measure K) := by
        exact integral_map hval.aemeasurable (hA i).aestronglyMeasurable
      rw [heq]
      exact hμ i
