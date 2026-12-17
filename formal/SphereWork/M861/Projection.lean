import SphereTasks.Part8C

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

namespace SphereWork.M861

abbrev EEdge (n : ℕ) := EuclideanSpace ℝ (ChordIndex n)

noncomputable def edgeToE (n : ℕ) : EdgeSpace n ≃ₗ[ℝ] EEdge n :=
  (WithLp.linearEquiv 2 ℝ (ChordIndex n → ℝ)).symm

@[simp] lemma edgeToE_apply_apply {n : ℕ} (x : EdgeSpace n) (e : ChordIndex n) :
    (edgeToE n x : ChordIndex n → ℝ) e = x e := rfl

@[simp] lemma edgeToE_symm_apply {n : ℕ} (x : EEdge n) :
    (edgeToE n).symm x = (x : ChordIndex n → ℝ) := rfl

lemma inner_edgeToE {n : ℕ} (x y : EdgeSpace n) :
    ⟪edgeToE n x, edgeToE n y⟫ = edgeScalar x y := by
  simp [edgeScalar, PiLp.inner_apply, edgeToE, WithLp.linearEquiv, mul_comm]

lemma edgeScalar_comm {n : ℕ} (x y : EdgeSpace n) :
    edgeScalar x y = edgeScalar y x := by
  simp only [edgeScalar, mul_comm]

noncomputable def orthE {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) : Submodule ℝ (EEdge n) :=
  V.map (edgeToE n).toLinearMap

lemma mem_orthE_iff {n : ℕ} {V : Submodule ℝ (EdgeSpace n)} {x : EdgeSpace n} :
    edgeToE n x ∈ orthE V ↔ x ∈ V := by
  simp [orthE]

noncomputable def proj {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) :
    EdgeSpace n →ₗ[ℝ] EdgeSpace n where
  toFun x := (edgeToE n).symm (((orthE V).orthogonalProjectionOnto (edgeToE n x)) : EEdge n)
  map_add' x y := by
    apply (edgeToE n).injective
    simp [map_add]
  map_smul' c x := by
    apply (edgeToE n).injective
    simp [map_smul]

lemma edgeToE_proj_apply {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) (x : EdgeSpace n) :
    edgeToE n (proj V x) =
      ((orthE V).orthogonalProjectionOnto (edgeToE n x) : EEdge n) := by
  unfold proj
  exact (edgeToE n).apply_symm_apply _

lemma proj_mem {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) (x : EdgeSpace n) :
    proj V x ∈ V := by
  rw [← mem_orthE_iff, edgeToE_proj_apply]
  exact ((orthE V).orthogonalProjectionOnto (edgeToE n x)).2

lemma sub_proj_orth {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) (x : EdgeSpace n) :
    ∀ y ∈ V, edgeScalar (x - proj V x) y = 0 := by
  intro y hy
  rw [← inner_edgeToE]
  have hyE : edgeToE n y ∈ orthE V := (mem_orthE_iff).2 hy
  have h := (orthE V).starProjection_inner_eq_zero (edgeToE n x) (edgeToE n y) hyE
  -- h : ⟪edgeToE n x - (orthE V).starProjection (edgeToE n x), edgeToE n y⟫ = 0
  have hproj : edgeToE n (x - proj V x) =
      edgeToE n x - (orthE V).starProjection (edgeToE n x) := by
    rw [map_sub, edgeToE_proj_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  rw [hproj]
  exact h

lemma eq_proj_of_mem_orth {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) {x w : EdgeSpace n}
    (hw : w ∈ V) (horth : ∀ y ∈ V, edgeScalar (x - w) y = 0) :
    proj V x = w := by
  apply (edgeToE n).injective
  rw [edgeToE_proj_apply]
  have hwE : edgeToE n w ∈ orthE V := (mem_orthE_iff).2 hw
  have horthE : ∀ y ∈ orthE V, ⟪edgeToE n x - edgeToE n w, y⟫ = 0 := by
    intro y hy
    obtain ⟨v, hv, hyv⟩ := (Submodule.mem_map.mp hy)
    rw [← hyv]
    change ⟪edgeToE n (x - w), edgeToE n v⟫ = 0
    rw [inner_edgeToE]
    exact horth v hv
  exact (orthE V).eq_starProjection_of_mem_of_inner_eq_zero hwE horthE

lemma proj_eq_self {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) {x : EdgeSpace n} (hx : x ∈ V) :
    proj V x = x :=
  eq_proj_of_mem_orth V hx (by intro y hy; simp [edgeScalar])

lemma proj_apply_add_sub {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) (x : EdgeSpace n) :
    proj V x + (x - proj V x) = x := by abel

lemma edgeScalar_self_eq_zero_iff {n : ℕ} (x : EdgeSpace n) :
    edgeScalar x x = 0 ↔ x = 0 := by
  rw [← inner_edgeToE, inner_self_eq_zero]
  simp

lemma eq_zero_of_orth_all {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) {x : EdgeSpace n}
    (h : ∀ y ∈ V, edgeScalar x y = 0) (hx : x ∈ V) : x = 0 := by
  have hx0 := h x hx
  exact (edgeScalar_self_eq_zero_iff x).1 hx0

end SphereWork.M861
