import SphereWork.M858.M3Tangency
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Kinematic contradictions for the two cut configurations of the repeated-edge graph. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix Topology
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-! ### Linear algebra helpers -/

lemma eq_zero_of_inner_unit_eq_zero {w : E} (h : ∀ z : E, ‖z‖ = 1 → ⟪z, w⟫ = 0) : w = 0 := by
  by_contra hw
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let z : E := ‖w‖⁻¹ • w
  have hz : ‖z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ hnorm]
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hinner := h z hz
  rw [show z = ‖w‖⁻¹ • w from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  have hne : ‖w‖⁻¹ * ‖w‖ ^ 2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (ne_of_gt hpos)) (pow_ne_zero 2 (ne_of_gt hpos))
  exact hne hinner

lemma eq_of_inner_eq_on_span {V : Finset (Fin 7)} {X : Points 7} {w w' : E}
    (hspan : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤)
    (h : ∀ j ∈ V, ⟪w, X j⟫ = ⟪w', X j⟫) : w = w' := by
  have horth : ∀ x ∈ Submodule.span ℝ (Set.range (fun j : V => X j.val)), ⟪w - w', x⟫ = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ⟪w - w', x⟫ = 0) ?_ ?_ ?_ ?_ hx
    · rintro x ⟨j, rfl⟩
      change ⟪w - w', X j.val⟫ = 0
      rw [inner_sub_left, h j.val j.property, sub_self]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
  have hzero : ⟪w - w', w - w'⟫ = 0 := by
    rw [hspan] at horth
    exact horth (w - w') Submodule.mem_top
  have hnorm : ‖w - w'‖ ^ 2 = 0 := by rwa [real_inner_self_eq_norm_sq] at hzero
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - w')]))

lemma skew_of_quad_zero {S : E →ₗ[ℝ] E} (h : ∀ z : E, ⟪S z, z⟫ = 0) :
    ∀ x y : E, ⟪S x, y⟫ + ⟪x, S y⟫ = 0 := by
  intro x y
  have hxy := h (x + y)
  have hx := h x
  have hy := h y
  simp only [map_add, inner_add_left, inner_add_right] at hxy
  have hcomm : ⟪S y, x⟫ = ⟪x, S y⟫ := real_inner_comm _ _
  rw [hcomm] at hxy
  linarith

lemma exists_linearMap_of_ker_le {M : Type*} [AddCommGroup M] [Module ℝ M]
    (L M' : M →ₗ[ℝ] E) (hsurj : LinearMap.range L = ⊤) (hker : L.ker ≤ M'.ker) :
    ∃ S : E →ₗ[ℝ] E, ∀ c : M, S (L c) = M' c := by
  let f : (M ⧸ L.ker) →ₗ[ℝ] E := Submodule.liftQ L.ker M' hker
  let e : (M ⧸ L.ker) ≃ₗ[ℝ] LinearMap.range L := LinearMap.quotKerEquivRange L
  let g : LinearMap.range L →ₗ[ℝ] E := f.comp e.symm.toLinearMap
  obtain ⟨S, hS⟩ := LinearMap.exists_extend g
  refine ⟨S, fun c => ?_⟩
  have hc : L c ∈ LinearMap.range L := ⟨c, rfl⟩
  have hSc : S (L c) = g ⟨L c, hc⟩ := by
    have := congrArg (fun h : LinearMap.range L →ₗ[ℝ] E => h ⟨L c, hc⟩) hS
    simpa using this
  rw [hSc]
  change f (e.symm ⟨L c, hc⟩) = M' c
  have he : e.symm ⟨L c, hc⟩ = Submodule.Quotient.mk c :=
    LinearMap.quotKerEquivRange_symm_apply_image L c hc
  rw [he]
  rfl

/-- Linear extension from a spanning subfamily. -/
lemma exists_linearMap_span {V : Finset (Fin 7)} {X v : Points 7}
    (hspan : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤)
    (hker : ∀ c : V → ℝ,
      (∑ j : V, c j • X j.val) = 0 → (∑ j : V, c j • v j.val) = 0) :
    ∃ S : E →ₗ[ℝ] E, ∀ j ∈ V, S (X j) = v j := by
  let L : (V → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (fun j : V => X j.val)
  let M' : (V → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (fun j : V => v j.val)
  have hsurj : LinearMap.range L = ⊤ := by
    rw [Fintype.range_linearCombination]
    exact hspan
  have hker' : L.ker ≤ M'.ker := by
    intro c hc
    have hL : L c = 0 := LinearMap.mem_ker.mp hc
    have hM : M' c = 0 := hker c (by simpa [L, Fintype.linearCombination_apply] using hL)
    exact LinearMap.mem_ker.mpr hM
  obtain ⟨S, hS⟩ := exists_linearMap_of_ker_le L M' hsurj hker'
  refine ⟨S, fun j hj => ?_⟩
  let jV : V := ⟨j, hj⟩
  let c : V → ℝ := fun k => if k = jV then 1 else 0
  have hc : L c = X j := by
    simp [L, Fintype.linearCombination_apply, c, jV]
  have hS' := hS c
  rw [hc] at hS'
  rw [hS']
  simp [M', Fintype.linearCombination_apply, c, jV]

/-- Rigid-motion lemma on a spanning subset: a tangent velocity with zero edge velocity
on all pairs in `V` extends to a global skew map. -/
lemma rigid_on_span {V : Finset (Fin 7)} {X w : Points 7}
    (hspan : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤)
    (htan : Tangent X w)
    (hzero : ∀ j ∈ V, ∀ k ∈ V, edgeD X w j k = 0) :
    ∃ S : E →ₗ[ℝ] E, (∀ x y, ⟪S x, y⟫ + ⟪x, S y⟫ = 0) ∧ ∀ j ∈ V, w j = S (X j) := by
  have hker : ∀ c : V → ℝ,
      (∑ j : V, c j • X j.val) = 0 → (∑ j : V, c j • w j.val) = 0 := by
    intro c hc
    apply eq_of_inner_eq_on_span hspan
    intro i hi
    have hsum1 : ∑ j : V, c j * ⟪X i, w j.val⟫ = ⟪X i, ∑ j : V, c j • w j.val⟫ := by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_smul_right]
    have hsum2 : ∑ j : V, c j * ⟪w i, X j.val⟫ = ⟪w i, ∑ j : V, c j • X j.val⟫ := by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_smul_right]
    have hterm : ∀ j : V, ⟪X i, w j.val⟫ = -⟪w i, X j.val⟫ := by
      intro j
      have h := hzero i hi j.val j.property
      unfold edgeD at h
      linarith
    have hneg : ∑ j : V, c j * ⟪X i, w j.val⟫ =
        - ∑ j : V, c j * ⟪w i, X j.val⟫ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hterm j, mul_neg]
    rw [hsum1, hsum2, hc, inner_zero_right, neg_zero] at hneg
    rw [real_inner_comm, inner_zero_left]
    exact hneg
  obtain ⟨S, hS⟩ := exists_linearMap_span hspan (X := X) (v := w) hker
  refine ⟨S, ?_, fun j hj => (hS j hj).symm⟩
  intro x y
  have hx : x ∈ Submodule.span ℝ (Set.range (fun j : V => X j.val)) := by
    rw [hspan]; exact Submodule.mem_top
  have hy : y ∈ Submodule.span ℝ (Set.range (fun j : V => X j.val)) := by
    rw [hspan]; exact Submodule.mem_top
  have hbilin : ∀ x ∈ Submodule.span ℝ (Set.range (fun j : V => X j.val)),
      ∀ y ∈ Submodule.span ℝ (Set.range (fun j : V => X j.val)),
        ⟪S x, y⟫ + ⟪x, S y⟫ = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∀ y ∈
      Submodule.span ℝ (Set.range (fun j : V => X j.val)),
        ⟪S x, y⟫ + ⟪x, S y⟫ = 0) ?_ ?_ ?_ ?_ hx
    · rintro x ⟨i, rfl⟩
      intro y hy
      refine Submodule.span_induction (p := fun y _ => ⟪S (X i), y⟫ + ⟪X i, S y⟫ = 0)
        ?_ ?_ ?_ ?_ hy
      · rintro y ⟨j, rfl⟩
        have h := hzero i i.property j.val j.property
        unfold edgeD at h
        simpa [hS i i.property, hS j j.property] using h
      · simp
      · intro y z _ _ hy hz
        simp only [map_add, inner_add_right]
        linarith
      · intro c y _ hy
        simp only [map_smul, inner_smul_right]
        linear_combination c * hy
    · simp
    · intro x z _ _ hx hz y hy
      simp only [map_add, inner_add_left]
      have h1 := hx y hy
      have h2 := hz y hy
      linarith
    · intro c x _ hx y hy
      rw [map_smul, real_inner_smul_left, real_inner_smul_left]
      have h1 := hx y hy
      linear_combination c * h1
  exact hbilin x hx y hy

end Sphere.Proofs.M858Work

namespace Sphere.Proofs.M858Work

lemma skew_inner_self_zero {S : E →ₗ[ℝ] E}
    (h : ∀ x y, ⟪S x, y⟫ + ⟪x, S y⟫ = 0) (x : E) : ⟪S x, x⟫ = 0 := by
  have hx := h x x
  have hcomm : ⟪x, S x⟫ = ⟪S x, x⟫ := real_inner_comm _ _
  linarith

lemma skew_adjoint_eq_neg {S : E →ₗ[ℝ] E}
    (h : ∀ x y, ⟪S x, y⟫ + ⟪x, S y⟫ = 0) : S.adjoint = -S := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [LinearMap.adjoint_inner_left, LinearMap.neg_apply, inner_neg_left]
  have hx := h x y
  linarith

lemma edgeD_skew_zero {X : Points 7} {S : E →ₗ[ℝ] E}
    (h : ∀ x y, ⟪S x, y⟫ + ⟪x, S y⟫ = 0) (i j : Fin 7) :
    edgeD X (fun k => S (X k)) i j = 0 := by
  unfold edgeD
  exact h (X i) (X j)

lemma edgeD_sub (X u v : Points 7) (i j : Fin 7) :
    edgeD X (u - v) i j = edgeD X u i j - edgeD X v i j := by
  unfold edgeD
  simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]
  ring

lemma quad_zero_of_unit {S : E →ₗ[ℝ] E}
    (h : ∀ z : E, ‖z‖ = 1 → ⟪S z, z⟫ = 0) : ∀ z : E, ⟪S z, z⟫ = 0 := by
  intro z
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : E := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by
      rw [show u = ‖z‖⁻¹ • z from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have hzu : z = ‖z‖ • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
    have hu0 := h u hu
    rw [hzu, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring_nf
    rw [hu0, mul_zero]

lemma edgeD_comm (X v : Points 7) (i j : Fin 7) :
    edgeD X v i j = edgeD X v j i := by
  unfold edgeD
  rw [real_inner_comm (v i), real_inner_comm (X i)]
  ring

def chordOf {i j : Fin 7} (hij : i ≠ j) : ChordIndex 7 :=
  if h : i < j then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hij)⟩

lemma chordOf_or {i j : Fin 7} (hij : i ≠ j) :
    ((chordOf hij).val.1 = i ∧ (chordOf hij).val.2 = j) ∨
      ((chordOf hij).val.1 = j ∧ (chordOf hij).val.2 = i) := by
  unfold chordOf
  by_cases h : i < j
  · simp [h]
  · simp [h]

lemma edgeD_eq_zero_of_chord {X w : Points 7} {V : Finset (Fin 7)}
    (htan : Tangent X w)
    (hzero : ∀ e : ChordIndex 7, e.val.1 ∈ V → e.val.2 ∈ V →
      edgeD X w e.val.1 e.val.2 = 0)
    {i j : Fin 7} (hi : i ∈ V) (hj : j ∈ V) : edgeD X w i j = 0 := by
  by_cases hij : i = j
  · subst hij
    unfold edgeD
    have hcomm : ⟪w i, X i⟫ = ⟪X i, w i⟫ := real_inner_comm _ _
    rw [hcomm, htan i, add_zero]
  · let e := chordOf hij
    have hz := hzero e (by
      rcases chordOf_or hij with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · rw [h1]; exact hi
      · rw [h1]; exact hj) (by
      rcases chordOf_or hij with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · rw [h2]; exact hj
      · rw [h2]; exact hi)
    rcases chordOf_or hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [e, h1, h2] using hz
    · rw [edgeD_comm X w i j]
      simpa [e, h1, h2] using hz

lemma edgeVelocity_eq_iff_edgeD (Y v : Points 7) (b : EdgeSpace 7) :
    edgeVelocity Y v = b ↔ ∀ e : ChordIndex 7, edgeD Y v e.val.1 e.val.2 = b e := by
  constructor
  · intro h e; exact congrFun h e
  · intro h; funext e; exact h e

lemma chordOf_mem_cross {i j : Fin 7} (hij : i ≠ j) {U V : Finset (Fin 7)}
    (hdisj : ∀ k, k ∈ U → k ∈ V → False) (hiU : i ∈ U) (hjV : j ∈ V) :
    ¬ ((chordOf hij).val.1 ∈ U ∧ (chordOf hij).val.2 ∈ U) ∧
    ¬ ((chordOf hij).val.1 ∈ V ∧ (chordOf hij).val.2 ∈ V) := by
  constructor
  · intro hU
    rcases chordOf_or hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hU; exact hdisj j hU.2 hjV
    · rw [h1] at hU; exact hdisj j hU.1 hjV
  · intro hV
    rcases chordOf_or hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hV; exact hdisj i hiU hV.1
    · rw [h2] at hV; exact hdisj i hiU hV.2

/-- Normalize a tangent velocity at a block rotation so that it agrees with a fixed
velocity on the fixed block `V`. -/
lemma normalize_velocity_on_V {X Y : Points 7} {U V : Finset (Fin 7)} {b : EdgeSpace 7}
    {vQ v0 : Points 7}
    (hspanV : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤)
    (hYV : ∀ j ∈ V, Y j = X j)
    (hvQtan : Tangent Y vQ) (hv0tan : Tangent X v0)
    (hvQE : edgeVelocity Y vQ = b) (hv0E : edgeVelocity X v0 = b) :
    ∃ vQ' : Points 7, Tangent Y vQ' ∧ edgeVelocity Y vQ' = b ∧ ∀ j ∈ V, vQ' j = v0 j := by
  classical
  let w : Points 7 := fun j => if j ∈ V then vQ j - v0 j else 0
  have hwtan : Tangent X w := by
    intro j
    by_cases hj : j ∈ V
    · simp only [w, if_pos hj]
      have h1 := hvQtan j
      rw [hYV j hj] at h1
      have h2 := hv0tan j
      rw [inner_sub_right, h1, h2, sub_self]
    · simp [w, hj]
  have hwedge : ∀ e : ChordIndex 7, e.val.1 ∈ V → e.val.2 ∈ V →
      edgeD X w e.val.1 e.val.2 = 0 := by
    intro e he1 he2
    have hwform : edgeD X w e.val.1 e.val.2 =
        edgeD Y vQ e.val.1 e.val.2 - edgeD X v0 e.val.1 e.val.2 := by
      unfold edgeD
      simp only [w, if_pos he1, if_pos he2, Pi.sub_apply, inner_sub_left, inner_sub_right]
      rw [← hYV e.val.1 he1, ← hYV e.val.2 he2]
      ring
    have hQ : edgeD Y vQ e.val.1 e.val.2 = b e := by
      simpa [edgeVelocity] using congrFun hvQE e
    have h0 : edgeD X v0 e.val.1 e.val.2 = b e := by
      simpa [edgeVelocity] using congrFun hv0E e
    rw [hwform, hQ, h0, sub_self]
  have hwpair : ∀ j ∈ V, ∀ k ∈ V, edgeD X w j k = 0 :=
    fun j hj k hk => edgeD_eq_zero_of_chord hwtan hwedge hj hk
  obtain ⟨A, hAskew, hA⟩ := rigid_on_span (V := V) (X := X) (w := w)
    hspanV hwtan hwpair
  let vQ' : Points 7 := fun j => vQ j - A (Y j)
  refine ⟨vQ', ?_, ?_, ?_⟩
  · intro j
    simp only [vQ', Pi.sub_apply, inner_sub_right]
    rw [hvQtan j, zero_sub, neg_eq_zero]
    rw [real_inner_comm]
    exact skew_inner_self_zero hAskew (Y j)
  · funext e
    have h1 := congrFun hvQE e
    have hA0 : edgeD Y (fun k => A (Y k)) e.val.1 e.val.2 = 0 :=
      edgeD_skew_zero hAskew e.val.1 e.val.2
    have hsub := edgeD_sub Y vQ (fun k => A (Y k)) e.val.1 e.val.2
    change edgeD Y vQ' e.val.1 e.val.2 = b e
    rw [show vQ' = vQ - (fun k => A (Y k)) from rfl, hsub, hA0, sub_zero]
    simpa [edgeVelocity] using h1
  · intro j hj
    have hY := hYV j hj
    have hwj : w j = vQ j - v0 j := by simp [w, hj]
    have hAeq : A (Y j) = vQ j - v0 j := by
      rw [hY]
      rw [← hA j hj]
      exact hwj
    simp only [vQ', hAeq]
    abel

/-- The cross-edge inner product relation for a normalized velocity. -/
lemma cross_inner_zero {X Y : Points 7} {U V : Finset (Fin 7)} {b : EdgeSpace 7}
    {v v0 : Points 7} {i j : Fin 7}
    (hdisj : ∀ k, k ∈ U → k ∈ V → False)
    (hbZero : ∀ e : ChordIndex 7,
      ¬ (e.val.1 ∈ U ∧ e.val.2 ∈ U) → ¬ (e.val.1 ∈ V ∧ e.val.2 ∈ V) → b e = 0)
    (hYV : ∀ k ∈ V, Y k = X k)
    (hvE : edgeVelocity Y v = b) (hv0E : edgeVelocity X v0 = b)
    (hvV : ∀ k ∈ V, v k = v0 k)
    (hiU : i ∈ U) (hjV : j ∈ V) :
    ⟪v i, X j⟫ + ⟪Y i, v0 j⟫ = 0 := by
  have hij : i ≠ j := fun h => hdisj i hiU (h ▸ hjV)
  let e := chordOf hij
  have hzero := (chordOf_mem_cross hij hdisj hiU hjV)
  have hbz : b e = 0 := hbZero e hzero.1 hzero.2
  have heq : edgeD Y v e.val.1 e.val.2 = b e := by
    simpa [edgeVelocity] using congrFun hvE e
  have heq0 : edgeD X v0 e.val.1 e.val.2 = b e := by
    simpa [edgeVelocity] using congrFun hv0E e
  rw [hbz] at heq heq0
  rcases chordOf_or hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1e : e.val.1 = i := h1
    have h2e : e.val.2 = j := h2
    rw [h1e, h2e] at heq heq0
    unfold edgeD at heq
    rw [hYV j hjV, hvV j hjV] at heq
    exact heq
  · have h1e : e.val.1 = j := h1
    have h2e : e.val.2 = i := h2
    rw [h1e, h2e] at heq heq0
    unfold edgeD at heq
    rw [hvV j hjV, hYV j hjV] at heq
    linarith [real_inner_comm (v0 j) (Y i), real_inner_comm (X j) (v i)]

/-- Separating (disjoint blocks) case: tangency for all relative rotations forces `b = 0`. -/
lemma separating_case_tangent_zero {X : Points 7} (hconf : Configuration X)
    {U V : Finset (Fin 7)}
    (hdisj : ∀ i, i ∈ U → i ∈ V → False)
    (hcover : ∀ i, i ∈ U ∨ i ∈ V)
    (hspanV : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤)
    (hUne : ∃ i, i ∈ U)
    {b : EdgeSpace 7} (hbW : b ∈ gramTangent X)
    (hbZero : ∀ e : ChordIndex 7,
      ¬ (e.val.1 ∈ U ∧ e.val.2 ∈ U) → ¬ (e.val.1 ∈ V ∧ e.val.2 ∈ V) → b e = 0)
    (hall : ∀ (u : E), ‖u‖ = 1 → ∀ θ : ℝ, b ∈ gramTangent (rotPoints U u θ X)) :
    b = 0 := by
  classical
  obtain ⟨i0, hi0U⟩ := hUne
  obtain ⟨v0, hv0tan, hv0E⟩ := exists_velocity_of_mem_gramTangent hbW
  -- Kernel inclusion for v0|V
  have hkernel : ∀ c : V → ℝ, (∑ j : V, c j • X j.val) = 0 →
      (∑ j : V, c j • v0 j.val) = 0 := by
    intro c hc
    apply eq_zero_of_inner_unit_eq_zero
    intro z hz
    obtain ⟨u, θ, hu, huθ⟩ := exists_rotAxis_eq (X i0) z (hconf.2 i0) hz
    have hbQ : b ∈ gramTangent (rotPoints U u θ X) := hall u hu θ
    obtain ⟨vQ, hvQtan, hvQE⟩ := exists_velocity_of_mem_gramTangent hbQ
    have hYV : ∀ j ∈ V, rotPoints U u θ X j = X j := by
      intro j hj
      rw [rotPoints_apply_out]
      intro hjU
      exact hdisj j hjU hj
    obtain ⟨vQ', hvQ'tan, hvQ'E, hvQ'V⟩ := normalize_velocity_on_V (U := U) hspanV hYV
      hvQtan hv0tan hvQE hv0E
    have hx0 : rotPoints U u θ X i0 = z := by
      rw [rotPoints_apply_in hi0U]; exact huθ
    have hsum : ∀ j : V, ⟪vQ' i0, X j.val⟫ + ⟪z, v0 j.val⟫ = 0 := by
      intro j
      have h := cross_inner_zero hdisj hbZero hYV hvQ'E hv0E hvQ'V hi0U j.property
      rw [hx0] at h
      exact h
    have hinner : ⟪vQ' i0, ∑ j : V, c j • X j.val⟫ + ⟪z, ∑ j : V, c j • v0 j.val⟫ = 0 := by
      calc
        ⟪vQ' i0, ∑ j : V, c j • X j.val⟫ + ⟪z, ∑ j : V, c j • v0 j.val⟫
            = (∑ j : V, c j * ⟪vQ' i0, X j.val⟫) +
              (∑ j : V, c j * ⟪z, v0 j.val⟫) := by
                congr 1
                · rw [inner_sum]; apply Finset.sum_congr rfl; intro j _; rw [real_inner_smul_right]
                · rw [inner_sum]; apply Finset.sum_congr rfl; intro j _; rw [real_inner_smul_right]
        _ = ∑ j : V, c j * (⟪vQ' i0, X j.val⟫ + ⟪z, v0 j.val⟫) := by
                rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by
                apply Finset.sum_eq_zero; intro j _; rw [hsum j, mul_zero]
    rw [hc, inner_zero_right, zero_add] at hinner
    simpa [real_inner_comm] using hinner
  obtain ⟨S, hS⟩ := exists_linearMap_span (V := V) (X := X) (v := v0) hspanV hkernel
  -- Show S is skew
  have hquad : ∀ z : E, ‖z‖ = 1 → ⟪S z, z⟫ = 0 := by
    intro z hz
    obtain ⟨u, θ, hu, huθ⟩ := exists_rotAxis_eq (X i0) z (hconf.2 i0) hz
    have hbQ : b ∈ gramTangent (rotPoints U u θ X) := hall u hu θ
    obtain ⟨vQ, hvQtan, hvQE⟩ := exists_velocity_of_mem_gramTangent hbQ
    have hYV : ∀ j ∈ V, rotPoints U u θ X j = X j := by
      intro j hj
      rw [rotPoints_apply_out]
      intro hjU; exact hdisj j hjU hj
    obtain ⟨vQ', hvQ'tan, hvQ'E, hvQ'V⟩ := normalize_velocity_on_V (U := U) hspanV hYV
      hvQtan hv0tan hvQE hv0E
    have hx0 : rotPoints U u θ X i0 = z := by
      rw [rotPoints_apply_in hi0U]; exact huθ
    have hform : vQ' i0 = -S.adjoint z := by
      apply eq_of_inner_eq_on_span hspanV
      intro j hj
      have hcross := cross_inner_zero hdisj hbZero hYV hvQ'E hv0E hvQ'V hi0U hj
      rw [hx0] at hcross
      rw [← hS j hj] at hcross
      have hneg : ⟪-S.adjoint z, X j⟫ = -⟪z, S (X j)⟫ := by
        change ⟪-(S.adjoint z), X j⟫ = -⟪z, S (X j)⟫
        rw [inner_neg_left, LinearMap.adjoint_inner_left]
      rw [hneg]
      linarith
    have ht := hvQ'tan i0
    rw [hx0, hform] at ht
    rw [inner_neg_right] at ht
    have hadj : ⟪z, S.adjoint z⟫ = ⟪S z, z⟫ := LinearMap.adjoint_inner_right S z z
    rw [hadj] at ht
    linarith
  have hquadall : ∀ z : E, ⟪S z, z⟫ = 0 := quad_zero_of_unit hquad
  have hSkew : ∀ x y : E, ⟪S x, y⟫ + ⟪x, S y⟫ = 0 := skew_of_quad_zero hquadall
  have hSadj : S.adjoint = -S := skew_adjoint_eq_neg hSkew
  -- Show v0 = S ∘ X on all vertices
  have hv0_eq : ∀ i : Fin 7, v0 i = S (X i) := by
    intro i
    by_cases hiV : i ∈ V
    · exact (hS i hiV).symm
    · have hiU : i ∈ U := by
        rcases hcover i with hU | hV
        · exact hU
        · exact absurd hV hiV
      -- formula with Q = identity velocity v0
      have hformula : v0 i = -S.adjoint (X i) := by
        apply eq_of_inner_eq_on_span hspanV
        intro j hj
        -- use cross_inner_zero with Y=X, v=v0? vQ'=v0, v0=v0
        have hcross := cross_inner_zero hdisj hbZero (Y := X) (v := v0) (v0 := v0)
          (fun k hk => rfl) hv0E hv0E (fun k hk => rfl) hiU hj
        -- hcross : ⟪v0 i, X j⟫ + ⟪X i, v0 j⟫ = 0
        rw [← hS j hj] at hcross
        have hneg : ⟪-S.adjoint (X i), X j⟫ = -⟪X i, S (X j)⟫ := by
          change ⟪-(S.adjoint (X i)), X j⟫ = -⟪X i, S (X j)⟫
          rw [inner_neg_left, LinearMap.adjoint_inner_left]
        rw [hneg]
        linarith
      rw [hformula, hSadj]
      simp
  -- conclude b = 0
  have hvfun : v0 = fun i => S (X i) := funext hv0_eq
  have hbzero : b = 0 := by
    rw [← hv0E, hvfun]
    funext e
    exact edgeD_skew_zero hSkew e.val.1 e.val.2
  exact hbzero

end Sphere.Proofs.M858Work
