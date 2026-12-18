import SphereWork.M858.StressCore
import SphereWork.M858.TangentKernel
import Mathlib.Tactic.LinearCombination

/-! Basic stress, projection, and tangent-vector constructions for M858. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-! ### Basic properties of the edge scalar product -/

lemma edgeScalar_symm (a b : EdgeSpace 7) : edgeScalar a b = edgeScalar b a := by
  simp only [edgeScalar, mul_comm]

lemma edgeScalar_sub_left (a b c : EdgeSpace 7) :
    edgeScalar (a - b) c = edgeScalar a c - edgeScalar b c := by
  simp only [edgeScalar, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma edgeScalar_sub_right (a b c : EdgeSpace 7) :
    edgeScalar a (b - c) = edgeScalar a b - edgeScalar a c := by
  simp only [edgeScalar, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma edgeScalar_add_left (a b c : EdgeSpace 7) :
    edgeScalar (a + b) c = edgeScalar a c + edgeScalar b c := by
  simp only [edgeScalar, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma edgeScalar_smul_left (r : ℝ) (a b : EdgeSpace 7) :
    edgeScalar (r • a) b = r * edgeScalar a b := by
  simp only [edgeScalar, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he
  ring

lemma edgeScalar_zero_left (a : EdgeSpace 7) : edgeScalar 0 a = 0 := by
  simp [edgeScalar]

/-- Orthogonal projection onto any subspace of the edge space (copied from
the proof of M852). -/
lemma edgeProject (W : Submodule ℝ (EdgeSpace 7)) (a : EdgeSpace 7) :
    ∃ w ∈ W, (∀ v ∈ W, edgeScalar (a - w) v = 0) := by
  let L : EdgeSpace 7 →ₗ[ℝ] Module.Dual ℝ W :=
    W.subtype.dualMap ∘ₗ (dotProductEquiv ℝ (ChordIndex 7)).toLinearMap
  let D : W →ₗ[ℝ] Module.Dual ℝ W := L.domRestrict W
  have ev (x : EdgeSpace 7) (v : W) : L x v = x ⬝ᵥ v.val := by
    simp only [L, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply,
      LinearEquiv.coe_coe, dotProductEquiv_apply_apply]
  have ev' (x : W) : D x = L x.val := rfl
  have inj : Function.Injective D := by
    intro x y h
    rw [ev', ev'] at h
    have hh := LinearMap.congr_fun h (x - y)
    rw [ev, ev, ← sub_eq_zero, ← sub_dotProduct, Submodule.coe_sub,
      dotProduct_self_eq_zero, sub_eq_zero] at hh
    exact Subtype.ext hh
  have rank : Module.finrank ℝ W = Module.finrank ℝ (Module.Dual ℝ W) :=
    Subspace.dual_finrank_eq.symm
  have surj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj
  obtain ⟨w, hw⟩ := surj (L a)
  refine ⟨w.val, w.property, ?_⟩
  intro v hv
  have h := LinearMap.congr_fun hw ⟨v, hv⟩
  rw [ev', ev, ev] at h
  change (a - w.val) ⬝ᵥ v = 0
  rw [sub_dotProduct, sub_eq_zero]
  exact h.symm

/-- If the orthogonal projection onto the tangent space preserves the grouping
subspace, then it also preserves the orthogonal complement of that subspace. -/
lemma projection_mem_sperp {X : Points 7}
    (hpres : preservesClasses X (edgeClasses X)) {a : EdgeSpace 7}
    (ha : ∀ s ∈ edgeClasses X, edgeScalar a s = 0) :
    ∃ w ∈ gramTangent X,
      (∀ v ∈ gramTangent X, edgeScalar (a - w) v = 0) ∧
      (∀ s ∈ edgeClasses X, edgeScalar w s = 0) ∧
      (∀ s ∈ edgeClasses X, edgeScalar (a - w) s = 0) := by
  obtain ⟨w, hwW, hwperp⟩ := edgeProject (gramTangent X) a
  have hwS : ∀ s ∈ edgeClasses X, edgeScalar w s = 0 := by
    intro s hs
    obtain ⟨ws, hwsW, hwsS, hwsperp⟩ := hpres s hs
    have h1 : edgeScalar w (s - ws) = 0 := by
      rw [edgeScalar_symm]
      exact hwsperp w hwW
    have h2 : edgeScalar (a - w) ws = 0 := hwperp ws hwsW
    have haws : edgeScalar a ws = 0 := ha ws hwsS
    have hwws : edgeScalar w ws = 0 := by
      rw [edgeScalar_sub_left, haws, zero_sub, neg_eq_zero] at h2
      exact h2
    calc
      edgeScalar w s = edgeScalar w ((s - ws) + ws) := by rw [sub_add_cancel]
      _ = edgeScalar w (s - ws) + edgeScalar w ws := edgeScalar_add_right _ _ _
      _ = 0 := by rw [h1, hwws, add_zero]
  have hsubS : ∀ s ∈ edgeClasses X, edgeScalar (a - w) s = 0 := by
    intro s hs
    rw [edgeScalar_sub_left, ha s hs, hwS s hs, sub_zero]
  exact ⟨w, hwW, hwperp, hwS, hsubS⟩

lemma single_mem_edgeClasses_of_not_repeated {X : Points 7} {g : ChordIndex 7}
    (hg : g ∉ repeatedEdges X) : (Pi.single g (1 : ℝ) : EdgeSpace 7) ∈ edgeClasses X := by
  rw [mem_edgeClass_iff]
  intro e f hef
  by_contra hneq
  have hval : (Pi.single g (1 : ℝ) : EdgeSpace 7) e ≠
      (Pi.single g (1 : ℝ) : EdgeSpace 7) f := hneq
  simp only [Pi.single_apply] at hval
  by_cases heg : e = g
  · rw [heg] at hval hef
    have hfg : f ≠ g := by
      intro h; apply hval; simp [heg, h]
    simp [heg, hfg] at hval
    exact hg ⟨f, hfg.symm, hef⟩
  · by_cases hfg : f = g
    · rw [hfg] at hval hef
      simp [heg, hfg] at hval
      exact hg ⟨e, Ne.symm heg, hef.symm⟩
    · simp [heg, hfg] at hval

lemma sperp_zero_of_not_repeated {X : Points 7} {b : EdgeSpace 7}
    (hb : ∀ s ∈ edgeClasses X, edgeScalar b s = 0) {g : ChordIndex 7}
    (hg : g ∉ repeatedEdges X) : b g = 0 := by
  have hs := single_mem_edgeClasses_of_not_repeated hg
  have h := hb _ hs
  simpa [edgeScalar, Pi.single_apply] using h

/-! ### The tangent space as velocity edge derivatives -/

lemma edgeVelocity_add (X v w : Points 7) :
    edgeVelocity X (v + w) = edgeVelocity X v + edgeVelocity X w := by
  funext e
  simp only [edgeVelocity, Pi.add_apply, edgeD, Pi.add_apply, inner_add_left,
    inner_add_right, add_mul, Finset.sum_add_distrib]
  ring

lemma edgeVelocity_smul (X v : Points 7) (r : ℝ) :
    edgeVelocity X (r • v) = r • edgeVelocity X v := by
  funext e
  simp only [edgeVelocity, Pi.smul_apply, edgeD, Pi.smul_apply, smul_eq_mul,
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma exists_velocity_of_mem_gramTangent {X : Points 7} {b : EdgeSpace 7}
    (hb : b ∈ gramTangent X) : ∃ v, Tangent X v ∧ edgeVelocity X v = b := by
  unfold gramTangent at hb
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · rintro b ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · exact ⟨0, fun i => by simp, by funext e; simp [edgeVelocity, edgeD]⟩
  · intro x y _ _ hx hy
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨v + w, fun i => ?_, by rw [edgeVelocity_add]⟩
    simp only [Pi.add_apply, inner_add_right, hv i, hw i, add_zero]
  · intro r x _ hx
    obtain ⟨v, hv, rfl⟩ := hx
    refine ⟨r • v, fun i => ?_, by rw [edgeVelocity_smul]⟩
    simp only [Pi.smul_apply, real_inner_smul_right, hv i, mul_zero]

/-! ### Two-edge difference and nondegeneracy -/

/-- Difference of two edge coordinate vectors. -/
def diffEdge (e f : ChordIndex 7) : EdgeSpace 7 :=
  Pi.single e (1 : ℝ) - Pi.single f (1 : ℝ)

lemma edgeScalar_diff (e f : ChordIndex 7) (s : EdgeSpace 7) :
    edgeScalar (diffEdge e f) s = s e - s f := by
  simp [diffEdge, edgeScalar, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]

lemma diffEdge_mem_sperp {X : Points 7} {e f : ChordIndex 7}
    (h : gramEdges X e = gramEdges X f) :
    ∀ s ∈ edgeClasses X, edgeScalar (diffEdge e f) s = 0 := by
  intro s hs
  rw [edgeScalar_diff]
  exact sub_eq_zero.mpr ((mem_edgeClass_iff X s).mp hs e f h)

/-- Any two distinct chords differ in at least one endpoint. -/
lemma exists_endpoint_not_in {e f : ChordIndex 7} (hne : e ≠ f) :
    ∃ p : Fin 7, (p = e.val.1 ∨ p = e.val.2) ∧ p ≠ f.val.1 ∧ p ≠ f.val.2 := by
  classical
  let se : Finset (Fin 7) := {e.val.1, e.val.2}
  let sf : Finset (Fin 7) := {f.val.1, f.val.2}
  have hse : se.card = 2 := Finset.card_pair e.property.ne
  have hsf : sf.card = 2 := Finset.card_pair f.property.ne
  have hnonempty : (se \ sf).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsub : se ⊆ sf := by
      intro x hx
      by_contra hx'
      have : x ∈ se \ sf := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
      rw [h] at this
      exact Finset.notMem_empty x this
    have heq : se = sf := Finset.eq_of_subset_of_card_le hsub (by rw [hse, hsf])
    apply hne
    apply Subtype.ext
    have he := e.property
    have hf := f.property
    have hmem1 : e.val.1 ∈ sf := by
      rw [← heq]; simp [se]
    have hmem2 : e.val.2 ∈ sf := by
      rw [← heq]; simp [se]
    simp only [sf, Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · have hlt := he
      have hh : (e.val.1 : ℕ) = e.val.2 := by rw [h1, ← h2]
      omega
    · exact Prod.ext h1 h2
    · have hlt := hf
      have hh : (f.val.1 : ℕ) < f.val.2 := hlt
      have hh2 : (f.val.2 : ℕ) < f.val.1 := by rw [← h1, ← h2]; exact he
      omega
    · have hh : (e.val.1 : ℕ) = e.val.2 := by rw [h1, ← h2]
      omega
  obtain ⟨p, hp⟩ := hnonempty
  rw [Finset.mem_sdiff] at hp
  refine ⟨p, ?_, ?_, ?_⟩
  · simpa [se] using hp.1
  · intro h; exact hp.2 (by simp [sf, h])
  · intro h; exact hp.2 (by simp [sf, h])

/-- A tangent velocity supported at one vertex. -/
lemma tangent_vertex_velocity (hconf : Configuration X) (p q : Fin 7) :
    Tangent X (fun i => if i = p then X q - ⟪X p, X q⟫ • X p else 0) := by
  intro i
  by_cases hip : i = p
  · subst hip
    simp only [ite_true, inner_sub_right, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, hconf.2 i]
    ring
  · simp [hip]

lemma edgeVelocity_vertex_at (X : Points 7) (hconf : Configuration X)
    {p q : Fin 7} (hpq : p ≠ q) (e : ChordIndex 7)
    (he : (e.val.1 = p ∨ e.val.2 = p) ∧ (e.val.1 = q ∨ e.val.2 = q)) :
    let v : Points 7 := fun i => if i = p then X q - ⟪X p, X q⟫ • X p else 0
    edgeVelocity X v e = 1 - ⟪X p, X q⟫ ^ 2 := by
  intro v
  have hq : v q = 0 := by simp [v, hpq.symm]
  have hp : v p = X q - ⟪X p, X q⟫ • X p := by simp [v]
  rcases he with ⟨h1 | h1, h2 | h2⟩
  · exact absurd (h1.symm.trans h2) hpq
  · rw [edgeVelocity, edgeD, h1, h2, hp, hq]
    simp only [inner_sub_left, real_inner_smul_left, inner_zero_right, add_zero]
    rw [real_inner_self_eq_norm_sq, hconf.2 q]
    ring
  · rw [edgeVelocity, edgeD, h1, h2, hp, hq]
    simp only [inner_sub_right, real_inner_smul_right, inner_zero_left, zero_add]
    rw [real_inner_self_eq_norm_sq, hconf.2 q, real_inner_comm (X q) (X p)]
    ring
  · exact absurd (h1.symm.trans h2) hpq

lemma edgeVelocity_vertex_not_at (X : Points 7) (p q : Fin 7) (e : ChordIndex 7)
    (h1 : e.val.1 ≠ p) (h2 : e.val.2 ≠ p) :
    let v : Points 7 := fun i => if i = p then X q - ⟪X p, X q⟫ • X p else 0
    edgeVelocity X v e = 0 := by
  intro v
  rw [edgeVelocity, edgeD]
  simp [v, h1, h2]

/-- From two distinct chords, choose an endpoint `p` of the first not in the
second, and let `q` be the other endpoint of the first. -/
lemma chord_endpoint_pair {e f : ChordIndex 7} (hne : e ≠ f) :
    ∃ p q : Fin 7, p ≠ q ∧
      (e.val.1 = p ∨ e.val.2 = p) ∧ (e.val.1 = q ∨ e.val.2 = q) ∧
      p ≠ f.val.1 ∧ p ≠ f.val.2 := by
  obtain ⟨p, hp, hpf1, hpf2⟩ := exists_endpoint_not_in hne
  rcases hp with hp | hp
  · refine ⟨p, e.val.2, ?_, Or.inl hp.symm, Or.inr rfl, hpf1, hpf2⟩
    intro hpq
    have he := e.property
    have : (e.val.1 : ℕ) = e.val.2 := by rw [← hp, hpq]
    omega
  · refine ⟨p, e.val.1, ?_, Or.inr hp.symm, Or.inl rfl, hpf1, hpf2⟩
    intro hpq
    have he := e.property
    have : (e.val.1 : ℕ) = e.val.2 := by rw [← hp, hpq]
    omega

/-- A two-edge difference is not a normal stress for a configuration whose
inner products are all strictly bigger than `-499/500`. -/
lemma diffEdge_not_normalStress (hM855 : M855) {X : Points 7}
    (hsmall : smallSeven X) {e f : ChordIndex 7} (hne : e ≠ f) :
    ¬ NormalStress X (diffEdge e f) := by
  intro hnorm
  obtain ⟨p, q, hpq_ne, hep, heq, hpf1, hpf2⟩ := chord_endpoint_pair hne
  have hconf := hsmall.1
  have hinner_ge : (-499/500 : ℝ) < ⟪X p, X q⟫ := by
    apply (hM855 X hsmall).1
    rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
    · exact ⟨p, q, hlt, rfl⟩
    · exact ⟨q, p, hgt, (real_inner_comm _ _).symm⟩
  have hinner_le : ⟪X p, X q⟫ ≤ sevenCut := by
    rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
    · exact hsmall.2.1 p q hlt
    · simpa [real_inner_comm] using hsmall.2.1 q p hgt
  have hseven : sevenCut < 1 := by unfold sevenCut; norm_num
  have hsq : ⟪X p, X q⟫ ^ 2 < 1 := by
    have h1 : |⟪X p, X q⟫| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    nlinarith [abs_nonneg ⟪X p, X q⟫]
  let v : Points 7 := fun i => if i = p then X q - ⟪X p, X q⟫ • X p else 0
  have hv : Tangent X v := tangent_vertex_velocity hconf p q
  have hve : edgeVelocity X v e = 1 - ⟪X p, X q⟫ ^ 2 := by
    refine edgeVelocity_vertex_at X hconf hpq_ne e ⟨hep, heq⟩
  have hvf : edgeVelocity X v f = 0 := by
    refine edgeVelocity_vertex_not_at X p q f (Ne.symm hpf1) (Ne.symm hpf2)
  have hdiff := hnorm (edgeVelocity X v) (Submodule.subset_span ⟨v, hv, rfl⟩)
  rw [edgeScalar_diff, hve, hvf] at hdiff
  have hpos : 0 < 1 - ⟪X p, X q⟫ ^ 2 := by nlinarith
  linarith

/-! ### Construction of the nonzero tangent vector b -/

/-- For two distinct chords in the same Gram group, there is a nonzero tangent
edge vector `b` orthogonal to the grouping subspace, supported on repeated
edges, whose difference from `diffEdge e f` is a normal stress orthogonal to
the grouping subspace. -/
theorem exists_b (hM852 : M852) (hM855 : M855) {X : Points 7}
    (hsmall : smallSeven X) (hp : persistentAt X) {e f : ChordIndex 7}
    (hne : e ≠ f) (hef : gramEdges X e = gramEdges X f) :
    ∃ b v, Tangent X v ∧ edgeVelocity X v = b ∧
      (∀ s ∈ edgeClasses X, edgeScalar b s = 0) ∧
      (∀ g, g ∉ repeatedEdges X → b g = 0) ∧
      b ≠ 0 ∧ stressNull X (diffEdge e f - b) ∧
      b e = 1 - (diffEdge e f - b) e := by
  -- preservesClasses from persistence
  obtain ⟨m, U, Y, ffun, a, hfam, hstab, rfl⟩ := hp
  have hpre := (hM852 7 m U Y ffun hfam a hstab).1
  have haS : ∀ s ∈ edgeClasses (Y a), edgeScalar (diffEdge e f) s = 0 :=
    diffEdge_mem_sperp (X := Y a) hef
  obtain ⟨b, hbW, hbperp, hbS, hcS⟩ :=
    projection_mem_sperp (X := Y a) hpre haS
  have hbSfull : ∀ s ∈ edgeClasses (Y a), edgeScalar b s = 0 := hbS
  have hnS : stressNull (Y a) (diffEdge e f - b) := by
    refine ⟨?_,? _⟩
    · intro t ht
      exact hbperp t ht
    · intro s hs
      exact hcS s hs
  -- b is nonzero: otherwise diffEdge e f is a normal stress
  have hbne : b ≠ 0 := by
    intro hb0
    have hnorm : NormalStress (Y a) (diffEdge e f) := by
      intro t ht
      have := hbperp t ht
      simpa [hb0] using this
    exact diffEdge_not_normalStress hM855 hsmall hne hnorm
  obtain ⟨v, hv, hve⟩ := exists_velocity_of_mem_gramTangent hbW
  refine ⟨b, v, hv, hve, hbSfull, ?_, hbne, hnS, ?_⟩
  · intro g hg
    exact sperp_zero_of_not_repeated hbSfull hg
  · simp only [diffEdge, Pi.sub_apply, Pi.single_apply, ite_true, hne, ite_false, sub_zero]
    ring

end Sphere.Proofs.M858Work
