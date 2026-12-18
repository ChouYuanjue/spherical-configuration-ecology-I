import SphereWork.M864.RepeatedSpan

/-! Polarization on the zero-mass slice and comparison of `ker Phi` with `ker Bfull`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
set_option maxHeartbeats 800000

/-- `Bfull` evaluated on a coefficient vector in `kernelSet7 X`. -/
def BfullSet (X : Points 7) (a : blockIntersection X) (z : kernelSet7 X) : E :=
  vertexMap (velJ X a) z.val

lemma BfullSet_eq_Bfull (X : Points 7) (a : blockIntersection X) (z : kernelSet7 X)
    (hz : z.val ∈ kernelSpace X) :
    BfullSet X a z = Bfull X a ⟨z.val, hz⟩ := by
  exact (Bfull_apply X a ⟨z.val, hz⟩).symm

lemma mem_kernelSpace_of_mem_kernelSet {X : Points 7} {z : Vec 7}
    (hz : z ∈ kernelSet7 X) : z ∈ kernelSpace X := by
  change z ∈ (kernelSpace X : Set (Vec 7))
  rw [kernelSpace_set]; exact hz

/-- Kernel of the restriction map from the compressed range to the slice is the mass line. -/
lemma slice_restrict_ker_eq_mass (hM855 : M855) (hM863 : M863) (X : Points 7)
    (hsmall : smallSeven X) (hp : persistentAt X) (hbr : blockRank7 X = 3)
    (hdim2 : Module.finrank ℝ (sliceForms X) = 2)
    {P : kernelSet7 X → kernelSet7 X → ℝ}
    (hP : P ∈ (groupedCompression X).range) (hres : restrictK X P = 0) :
    ∃ lam : ℝ, P = lam • massRestriction X := by
  classical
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
  have hHdim : Module.finrank ℝ H = 3 := by
    have h := (hM863 X hsmall hp).1
    rw [← groupedCompression_range] at h
    rw [h, hbr]
  have hRrank := LinearMap.finrank_range_add_finrank_ker R
  rw [hrange, hHdim, hdim2] at hRrank
  have hkerdim : Module.finrank ℝ R.ker = 1 := by omega
  have hmassH : massRestriction X ∈ H := mass_mem_groupedRange X hsmall.1
  have hmassker : (⟨massRestriction X, hmassH⟩ : H) ∈ R.ker := by
    rw [LinearMap.mem_ker]
    exact massRestriction_mem_kernel_restrictK X
  have hmassne : massRestriction X ≠ 0 := massRestriction_ne_zero hM855 X hsmall
  let x0 : H := ⟨massRestriction X, hmassH⟩
  have hx0 : x0 ≠ 0 := by
    intro h
    apply hmassne
    exact congrArg Subtype.val h
  have hspan_le : Submodule.span ℝ ({x0} : Set H) ≤ R.ker := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hmassker
  have hspan_fr : Module.finrank ℝ (Submodule.span ℝ ({x0} : Set H)) = 1 := by
    simpa using finrank_span_singleton (K := ℝ) (V := H) (v := x0) hx0
  have hker_eq : R.ker = Submodule.span ℝ ({x0} : Set H) := by
    exact (Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)).symm
  let Px : H := ⟨P, hP⟩
  have hPx_ker : Px ∈ R.ker := by
    rw [LinearMap.mem_ker]
    exact hres
  have hPx_span : Px ∈ Submodule.span ℝ ({x0} : Set H) := by
    rw [← hker_eq]; exact hPx_ker
  rw [Submodule.mem_span_singleton] at hPx_span
  obtain ⟨lam, hlam⟩ := hPx_span
  refine ⟨lam, ?_⟩
  have := congrArg Subtype.val hlam
  simpa [Px, x0] using this.symm

/-- The compressed quadratic form attached to `Bfull a` lies in the compressed range. -/
lemma Bfull_form_mem_range (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (a : blockIntersection X) :
    (fun z w : kernelSet7 X => 2 * ⟪BfullSet X a z, BfullSet X a w⟫) ∈
      (groupedCompression X).range := by
  have hv : Tangent X (velJ X a) := (velJ_allowed X a).1
  have he : edgeVelocity X (velJ X a) = a.val := velJ_edgeVelocity X a
  have hc : edgeVelocity X (velJ X a) ∈ edgeClasses X := by
    rw [he]; exact a.property.2
  obtain ⟨c, hc', hform⟩ := hM862 X hsmall hp (velJ X a) hv hc
  refine ⟨⟨c, hc'⟩, ?_⟩
  funext z w
  change edgeBilinear c z.val w.val = 2 * ⟪BfullSet X a z, BfullSet X a w⟫
  have hzB : BfullSet X a z = ∑ i, z.val i • velJ X a i := rfl
  have hwB : BfullSet X a w = ∑ i, w.val i • velJ X a i := rfl
  rw [hzB, hwB]
  exact hform z.val z.property w.val w.property

lemma BfullSet_add_apply (X : Points 7) (a b : blockIntersection X) (z : kernelSet7 X) :
    BfullSet X (a + b) z = BfullSet X a z + BfullSet X b z := by
  change vertexMap (velJ X (a + b)) z.val =
    vertexMap (velJ X a) z.val + vertexMap (velJ X b) z.val
  rw [map_add]
  exact vertexMap_add_field (velJ X a) (velJ X b) z.val

/-- Polarization of the compressed forms lies in the compressed range. -/
lemma polarization_mem_range (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (a b : blockIntersection X) :
    (fun z w : kernelSet7 X =>
      ⟪BfullSet X a z, BfullSet X b w⟫ + ⟪BfullSet X b z, BfullSet X a w⟫) ∈
    (groupedCompression X).range := by
  classical
  let H := (groupedCompression X).range
  have hQa : (fun z w : kernelSet7 X => 2 * ⟪BfullSet X a z, BfullSet X a w⟫) ∈ H :=
    Bfull_form_mem_range hM862 hsmall hp a
  have hQb : (fun z w : kernelSet7 X => 2 * ⟪BfullSet X b z, BfullSet X b w⟫) ∈ H :=
    Bfull_form_mem_range hM862 hsmall hp b
  have hQab : (fun z w : kernelSet7 X => 2 * ⟪BfullSet X (a + b) z, BfullSet X (a + b) w⟫) ∈ H :=
    Bfull_form_mem_range hM862 hsmall hp (a + b)
  have hP : (1/2 : ℝ) • ((fun z w : kernelSet7 X => 2 * ⟪BfullSet X (a + b) z, BfullSet X (a + b) w⟫)
      - (fun z w : kernelSet7 X => 2 * ⟪BfullSet X a z, BfullSet X a w⟫)
      - (fun z w : kernelSet7 X => 2 * ⟪BfullSet X b z, BfullSet X b w⟫)) ∈ H :=
    H.smul_mem _ (H.sub_mem (H.sub_mem hQab hQa) hQb)
  convert hP using 1
  funext z w
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, BfullSet_add_apply,
    inner_add_left, inner_add_right]
  ring

/-- A mass vector in the kernel. -/
lemma exists_mass_kernel (hM855 : M855) (X : Points 7) (hsmall : smallSeven X) :
    ∃ w : Vec 7, w ∈ kernelSpace X ∧ coeffSum w ≠ 0 :=
  mass_nonzero_exists hM855 X hsmall

/-- Under the two-dimensional slice hypothesis, `ker Phi` is orthogonal to all values
of `Bfull` on the zero-mass slice. -/
lemma kernel_Phi_orth_values (hM862 : M862) (hM855 : M855) (hM863 : M863)
    (X : Points 7) (hsmall : smallSeven X) (hp : persistentAt X) (hbr : blockRank7 X = 3)
    (hdim2 : Module.finrank ℝ (sliceForms X) = 2)
    {w0 : Vec 7} (hw0K : w0 ∈ kernelSpace X) (hw0S : coeffSum w0 ≠ 0)
    {a : blockIntersection X} (ha : a ∈ (PhiLin X).ker)
    (b : blockIntersection X) (z : kernelZeroSum X) :
    ⟪(coeffSum w0)⁻¹ • Bfull X a ⟨w0, hw0K⟩,
      BfullSet X b ⟨z.val, mem_kernelSet_of_mem_kernelSpace z.property.1⟩⟫ = 0 := by
  classical
  let P : kernelSet7 X → kernelSet7 X → ℝ :=
    fun u v => ⟪BfullSet X a u, BfullSet X b v⟫ + ⟪BfullSet X b u, BfullSet X a v⟫
  have hPmem : P ∈ (groupedCompression X).range :=
    polarization_mem_range hM862 hsmall hp a b
  have hPhi0 : Phi X a = 0 := by
    have hlin : PhiLin X a = 0 := LinearMap.mem_ker.mp ha
    simpa [Phi] using hlin
  have hBaK0 : ∀ u : kernelZeroSum X,
      BfullSet X a ⟨u.val, mem_kernelSet_of_mem_kernelSpace u.property.1⟩ = 0 := by
    intro u
    have h := LinearMap.congr_fun hPhi0 u
    change vertexMap (velJ X a) u.val = 0 at h
    simpa [BfullSet] using h
  have hPzero : restrictK X P = 0 := by
    funext u v
    change P ⟨u.val, _⟩ ⟨v.val, _⟩ = 0
    simp only [P, hBaK0 u, hBaK0 v, inner_zero_left, inner_zero_right, add_zero]
  obtain ⟨lam, hlam⟩ := slice_restrict_ker_eq_mass hM855 hM863 X hsmall hp hbr hdim2 hPmem hPzero
  have hz := z
  have hzK : z.val ∈ kernelSpace X := z.property.1
  have hzS : coeffSum z.val = 0 := z.property.2
  have heval := congrFun (congrFun hlam ⟨z.val, mem_kernelSet_of_mem_kernelSpace hzK⟩)
    ⟨w0, mem_kernelSet_of_mem_kernelSpace hw0K⟩
  have hmass0 : (lam • massRestriction X)
      ⟨z.val, mem_kernelSet_of_mem_kernelSpace hzK⟩
      ⟨w0, mem_kernelSet_of_mem_kernelSpace hw0K⟩ = 0 := by
    simp [massRestriction, hzS]
  have hPval0 : P ⟨z.val, mem_kernelSet_of_mem_kernelSpace hzK⟩
      ⟨w0, mem_kernelSet_of_mem_kernelSpace hw0K⟩ = 0 := by
    rw [heval, hmass0]
  have hinner1 : ⟪BfullSet X b ⟨z.val, mem_kernelSet_of_mem_kernelSpace hzK⟩,
      BfullSet X a ⟨w0, mem_kernelSet_of_mem_kernelSpace hw0K⟩⟫ = 0 := by
    have h := hPval0
    simp only [P, hBaK0 z, inner_zero_left, zero_add] at h
    exact h
  have hfac := Bfull_factor_of_Phi_zero X hw0K hw0S a hPhi0 ⟨w0, hw0K⟩
  have hzB : BfullSet X a ⟨w0, mem_kernelSet_of_mem_kernelSpace hw0K⟩ =
      Bfull X a ⟨w0, hw0K⟩ := rfl
  rw [hzB, hfac, real_inner_smul_right] at hinner1
  have hinner : ⟪BfullSet X b ⟨z.val, mem_kernelSet_of_mem_kernelSpace hzK⟩,
      (coeffSum w0)⁻¹ • Bfull X a ⟨w0, hw0K⟩⟫ = 0 :=
    (mul_eq_zero.mp hinner1).resolve_left hw0S
  rw [real_inner_comm]
  exact hinner

end Sphere.Proofs.M864Work
