import SphereWork.M864.SliceRank
import SphereWork.M864.RankBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Column maps for the restricted compression `Phi` and their rank bounds. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-- Evaluation at a fixed vector of the zero-mass slice. -/
def evalCol (X : Points 7) (z : kernelZeroSum X) :
    (kernelZeroSum X →ₗ[ℝ] E) →ₗ[ℝ] E where
  toFun f := f z
  map_add' f g := rfl
  map_smul' c f := rfl

/-- The `i`-th column map of `Phi`. -/
def phiCol (X : Points 7) (e : Fin 3 → kernelZeroSum X) (i : Fin 3) :
    blockIntersection X →ₗ[ℝ] E :=
  (evalCol X (e i)).comp (PhiLin X)

@[simp] lemma phiCol_apply (X : Points 7) (e : Fin 3 → kernelZeroSum X)
    (i : Fin 3) (a : blockIntersection X) :
    phiCol X e i a = Phi X a (e i) := rfl

lemma colMap_phiCol_ker (X : Points 7) (e : Fin 3 → kernelZeroSum X)
    (hspan : ∀ z : kernelZeroSum X, z ∈ Submodule.span ℝ (Set.range e)) :
    (colMap (phiCol X e)).ker = (PhiLin X).ker := by
  ext a
  rw [colMap_ker]
  constructor
  · intro h
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro z
    have hz := hspan z
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro y ⟨i, rfl⟩
      exact h i
    · simp
    · intro y1 y2 _ _ h1 h2
      simp [map_add, h1, h2]
    · intro c y _ h1
      simp [map_smul, h1]
  · intro h i
    rw [LinearMap.mem_ker] at h
    change Phi X a (e i) = 0
    have := LinearMap.congr_fun h (e i)
    simpa [Phi, PhiLin] using this

lemma finrank_range_PhiLin_eq_colMap (X : Points 7) (e : Fin 3 → kernelZeroSum X)
    (hspan : ∀ z : kernelZeroSum X, z ∈ Submodule.span ℝ (Set.range e)) :
    Module.finrank ℝ (PhiLin X).range =
      Module.finrank ℝ (colMap (phiCol X e)).range := by
  have hk := colMap_phiCol_ker X e hspan
  have h1 := LinearMap.finrank_range_add_finrank_ker (PhiLin X)
  have h2 := LinearMap.finrank_range_add_finrank_ker (colMap (phiCol X e))
  rw [← hk] at h1
  omega

lemma edgeBilinear_smul_edge (c : ℝ) (a : EdgeSpace 7) (z w : Vec 7) :
    edgeBilinear (c • a) z w = c * edgeBilinear a z w := by
  unfold edgeBilinear
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The quadratic form of an allowed velocity lies in `sliceForms`. -/
lemma phiForm_mem_sliceForms (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (a : blockIntersection X) :
    (fun z w : kernelZeroSum X => ⟪Phi X a z, Phi X a w⟫) ∈ sliceForms X := by
  have hv : Tangent X (velJ X a) := (velJ_allowed X a).1
  have he : edgeVelocity X (velJ X a) = a.val := velJ_edgeVelocity X a
  have hc : edgeVelocity X (velJ X a) ∈ edgeClasses X := by
    rw [he]; exact a.property.2
  obtain ⟨c, hc', hform⟩ := hM862 X hsmall hp (velJ X a) hv hc
  rw [mem_sliceForms_iff]
  refine ⟨(1/2 : ℝ) • c, (edgeClasses X).smul_mem _ hc', ?_⟩
  funext z w
  change edgeBilinear ((1/2 : ℝ) • c) z.val w.val = ⟪Phi X a z, Phi X a w⟫
  rw [edgeBilinear_smul_edge]
  have hz7 : z.val ∈ kernelSet7 X := mem_kernelSet_of_mem_kernelSpace z.property.1
  have hw7 : w.val ∈ kernelSet7 X := mem_kernelSet_of_mem_kernelSpace w.property.1
  have h := hform z.val hz7 w.val hw7
  have hzsum : (∑ i, z.val i • velJ X a i) = Phi X a z := by
    rw [Phi_apply]
    change vertexMap (velJ X a) z.val = _
    rfl
  have hwsum : (∑ i, w.val i • velJ X a i) = Phi X a w := by
    rw [Phi_apply]
    change vertexMap (velJ X a) w.val = _
    rfl
  rw [hzsum, hwsum] at h
  linarith

lemma finiteDimensional_sliceForms (X : Points 7) :
    FiniteDimensional ℝ (sliceForms X) := by
  let H := (groupedCompression X).range
  let R : H →ₗ[ℝ] (kernelZeroSum X → kernelZeroSum X → ℝ) :=
    (restrictK X).domRestrict H
  have hrange : R.range = sliceForms X := by
    ext b
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, c.property, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
  rw [← hrange]
  exact LinearMap.finiteDimensional_range R

/-- In the two-dimensional case, a basis `metricForm, B1` of `sliceForms`. -/
lemma sliceForms_basis_dichotomy (hM855 : M855) (hM863 : M863) (X : Points 7)
    (hsmall : smallSeven X) (hp : persistentAt X) (hbr : blockRank7 X = 3) :
    Module.finrank ℝ (sliceForms X) ≤ 1 ∨
      ∃ B1 ∈ sliceForms X, B1 ∉ Submodule.span ℝ ({metricForm X} : Set _) ∧
        ∀ q ∈ sliceForms X, ∃ α β : ℝ, q = α • metricForm X + β • B1 := by
  classical
  have hX := fullRank_of_small hM855 X hsmall
  have hle := sliceForms_finrank_le_two hM855 hM863 X hsmall hp hbr
  by_cases h1 : Module.finrank ℝ (sliceForms X) ≤ 1
  · exact Or.inl h1
  · right
    haveI : FiniteDimensional ℝ (sliceForms X) := finiteDimensional_sliceForms X
    have hfr : Module.finrank ℝ (sliceForms X) = 2 := by omega
    have hmass_mem : metricForm X ∈ sliceForms X := metricForm_mem_sliceForms X hsmall.1
    have hmass_ne : metricForm X ≠ 0 := metricForm_ne_zero hM855 X hsmall
    have hnot : ∃ B1 ∈ sliceForms X, B1 ∉ Submodule.span ℝ ({metricForm X} : Set _) := by
      by_contra! h
      have hle' : sliceForms X ≤ Submodule.span ℝ ({metricForm X} : Set _) :=
        fun q hq => h q hq
      have hge : Submodule.span ℝ ({metricForm X} : Set _) ≤ sliceForms X :=
        Submodule.span_le.mpr (by
          intro q hq
          rw [Set.mem_singleton_iff] at hq
          subst q
          exact hmass_mem)
      have heq : sliceForms X = Submodule.span ℝ ({metricForm X} : Set _) :=
        le_antisymm hle' hge
      have hfr1 : Module.finrank ℝ (sliceForms X) = 1 := by
        rw [heq]
        simpa using finrank_span_singleton (K := ℝ) (V := kernelZeroSum X → kernelZeroSum X → ℝ)
          (v := metricForm X) hmass_ne
      omega
    obtain ⟨B1, hB1, hB1not⟩ := hnot
    refine ⟨B1, hB1, hB1not, ?_⟩
    let T : Submodule ℝ (kernelZeroSum X → kernelZeroSum X → ℝ) :=
      Submodule.span ℝ ({metricForm X, B1} : Set (kernelZeroSum X → kernelZeroSum X → ℝ))
    haveI : FiniteDimensional ℝ T := by
      dsimp only [T]
      exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
    have hTS : T ≤ sliceForms X := by
      rw [Submodule.span_le]
      intro q hq
      rcases hq with rfl | rfl
      · exact hmass_mem
      · exact hB1
    have hTle : Module.finrank ℝ T ≤ 2 := by
      have hcard := finrank_span_le_card (R := ℝ) ({metricForm X, B1} :
        Set (kernelZeroSum X → kernelZeroSum X → ℝ))
      have hc2 : ({metricForm X, B1} : Set (kernelZeroSum X → kernelZeroSum X → ℝ)).toFinset.card ≤ 2 := by
        have hsub : ({metricForm X, B1} : Set (kernelZeroSum X → kernelZeroSum X → ℝ)).toFinset ⊆
            ({metricForm X, B1} : Finset (kernelZeroSum X → kernelZeroSum X → ℝ)) := by
          intro x hx
          simpa using hx
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      exact hcard.trans hc2
    have hMspan : Submodule.span ℝ ({metricForm X} : Set _) ≤ T := by
      rw [Submodule.span_le]
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst q
      exact Submodule.subset_span (by simp)
    have hTge : 2 ≤ Module.finrank ℝ T := by
      by_contra hlt
      push_neg at hlt
      have hfrM : Module.finrank ℝ (Submodule.span ℝ ({metricForm X} : Set _)) = 1 := by
        simpa using finrank_span_singleton (K := ℝ)
          (V := kernelZeroSum X → kernelZeroSum X → ℝ) (v := metricForm X) hmass_ne
      have hTle1 : Module.finrank ℝ T ≤ 1 := by omega
      have hleM : Module.finrank ℝ (Submodule.span ℝ ({metricForm X} : Set _)) ≤
          Module.finrank ℝ T := Submodule.finrank_mono hMspan
      have hTeq : T = Submodule.span ℝ ({metricForm X} : Set _) := by
        exact (Submodule.eq_of_le_of_finrank_eq hMspan (by omega)).symm
      have : B1 ∈ Submodule.span ℝ ({metricForm X} : Set _) := by
        rw [← hTeq]
        exact Submodule.subset_span (by simp)
      exact hB1not this
    have hTeq : T = sliceForms X := by
      apply Submodule.eq_of_le_of_finrank_eq hTS
      omega
    intro q hq
    have hqT : q ∈ T := by rw [hTeq]; exact hq
    rw [Submodule.mem_span_pair] at hqT
    obtain ⟨α, β, hαβ⟩ := hqT
    exact ⟨α, β, hαβ.symm⟩

end Sphere.Proofs.M864Work
