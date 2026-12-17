import SphereTasks.Part8C

namespace Sphere.Proofs
open Sphere.Tasks

namespace M853
variable {n : ℕ}

private theorem mem_constant (s : ChordIndex n → ChordIndex n → Prop) (b : EdgeSpace n) :
    b ∈ constantOnEdges s ↔ ∀ i j, s i j → b i = b j := by
  refine ⟨?_, fun h => Submodule.subset_span h⟩
  intro hb
  induction hb using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun _ _ _ => rfl
  | add _ _ _ _ ih ik =>
    intro i j h
    simp only [Pi.add_apply, ih i j h, ik i j h]
  | smul _ _ _ ih =>
    intro i j h
    simp only [Pi.smul_apply, ih i j h]

/-- Restrict the ordinary dot product to the subspace and use its dual. -/
private theorem project {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (ι → ℝ)) (b : ι → ℝ) :
    ∃ w ∈ W, (∀ v ∈ W, (b-w) ⬝ᵥ v = 0) ∧
      ∀ u ∈ W, (∀ v ∈ W, (b-u) ⬝ᵥ v = 0) → u = w := by
  let L : (ι → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
    W.subtype.dualMap ∘ₗ (dotProductEquiv ℝ ι).toLinearMap
  let D : W →ₗ[ℝ] Module.Dual ℝ W := L.domRestrict W
  have ev (x : ι → ℝ) (v : W) : L x v = x ⬝ᵥ v.val := by
    simp only [L, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply,
      LinearEquiv.coe_coe, dotProductEquiv_apply_apply]
  have ev' (x : W) : D x = L x.val := rfl
  have inj : Function.Injective D := by
    intro x y h
    rw [ev',ev'] at h
    have hh := LinearMap.congr_fun h (x-y)
    rw [ev, ev, ← sub_eq_zero, ← sub_dotProduct, Submodule.coe_sub,
      dotProduct_self_eq_zero, sub_eq_zero] at hh
    exact Subtype.ext hh
  have rank : Module.finrank ℝ W = Module.finrank ℝ (Module.Dual ℝ W) :=
    Subspace.dual_finrank_eq.symm
  have surj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj
  obtain ⟨w, hw⟩ := surj (L b)
  refine ⟨w.val, w.property, ?_, ?_⟩
  · intro v hv
    rw [sub_dotProduct, sub_eq_zero, ← ev b ⟨v,hv⟩, ← ev w.val ⟨v,hv⟩, ← ev', hw]
  · intro u hu hv
    have eq : D ⟨u,hu⟩ = L b := by
      apply LinearMap.ext
      intro z
      rw [ev', ev, ev]
      have h := hv z.val z.property
      rw [sub_dotProduct, sub_eq_zero] at h
      exact h.symm
    exact congrArg Subtype.val (inj (eq.trans hw.symm))

end M853

theorem verifiedM853 : M853 := by
  intro n X
  -- Intersect the spaces of all compatible partitions. Two coordinates are
  -- equivalent precisely when this entire space fails to distinguish them.
  let good := fun s : ChordIndex n → ChordIndex n → Prop =>
    Equivalence s ∧ (∀ i j, s i j → gramEdges X i = gramEdges X j) ∧
      preservesClasses X (constantOnEdges s)
  let common := fun b : EdgeSpace n => ∀ s, good s → b ∈ constantOnEdges s
  let r := fun i j => ∀ b, common b → b i = b j
  have coarsest : ∀ s, good s → ∀ i j, s i j → r i j := by
    intro s hs i j hij b hb
    exact (M853.mem_constant s b).mp (hb s hs) i j hij
  refine ⟨r, ⟨fun i b _ => rfl, fun h b hb => (h b hb).symm,
    fun h k b hb => (h b hb).trans (k b hb)⟩, ?_, ?_,
    fun s e g p => coarsest s ⟨e,g,p⟩⟩
  · intro i j hij
    exact hij (gramEdges X) (fun s hs => (M853.mem_constant s _).mpr hs.2.1)
  · intro b hb
    obtain ⟨w, hw, horth, hu⟩ := M853.project (gramTangent X) b
    refine ⟨w, hw, (M853.mem_constant r w).mpr ?_, horth⟩
    have cw : common w := by
      intro s hs
      have bs : b ∈ constantOnEdges s :=
        (M853.mem_constant s b).mpr fun i j h =>
          (M853.mem_constant r b).mp hb i j (coarsest s hs i j h)
      obtain ⟨u, huW, huS, hres⟩ := hs.2.2 b bs
      rwa [← hu u huW hres]
    exact fun i j hij => hij w cw

end Sphere.Proofs
