import SphereWork.M815.M1.Mirror
import SphereWork.M815.Analytic
import SphereWork.M815.V814.Gap
import SphereWork.M815.V814.Energy
import SphereWork.M815.V814.Curvature
import SphereWork.M815.V814.Shell
import SphereWork.M815.V320
import SphereWork.M815.Closed

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815


/-! ## The reference configuration `P = designArc 0` -/

abbrev Pcfg : Points 7 := designArc 0

lemma Pcfg_config : Configuration Pcfg := arc_config 0

lemma Pcfg_design2 : IsDesign2 Pcfg := arc_design 0

lemma Pcfg_mirrorCount : mirrorCount Pcfg 1 := designArc_mirrorCount 0

lemma frameError_eq_zero_of_design2 {X : Points 7} (h : IsDesign2 X) :
    frameError X = 0 := by
  unfold frameError
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rw [h.2 a b]
  by_cases hab : a = b <;> simp [hab]

lemma centroid_norm_zero_of_design2 {X : Points 7} (h : IsDesign2 X) :
    ‖∑ i, X i‖ = 0 := by
  rw [h.1, norm_zero]

/-- Conjugated forms of the two defining moment conditions vanish at `Pcfg`. -/
lemma Pcfg_penalty (f : ℝ → ℝ) (a b : ℝ) :
    mirrorPenalty f a b Pcfg = Energy (dot f) Pcfg := by
  unfold mirrorPenalty
  have h1 : ‖∑ i, Pcfg i‖ ^ 2 = 0 := by
    rw [centroid_norm_zero_of_design2 Pcfg_design2]; ring
  have h2 : frameError Pcfg = 0 := frameError_eq_zero_of_design2 Pcfg_design2
  rw [h1, h2]
  ring

lemma hasType_of_shape {X Y : Points 7} {G : Set (E → E)} {L : List ℕ}
    (hs : shape X = shape Y) (h : HasType Y G L) : HasType X G L := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp hs
  have hperm : HasType (fun i => Y (σ i)) G L := (hasType_perm_iff Y σ G L).mp h
  have hQY : HasType (fun i => Q (Y (σ i))) G L :=
    (hasType_orth_iff (fun i => Y (σ i)) Q G L).mp hperm
  rw [show X = fun i => Q (Y (σ i)) from funext hQ]
  exact hQY

lemma Pcfg_hasType : HasType Pcfg C2v [1, 2, 4] := by
  have h320 : HasType reference7 C2v [1, 2, 4] :=
    (Sphere.Work.M815.Proofs320.verifiedM320).2.2.1
  exact hasType_of_shape arc_zero h320

lemma iteratedDeriv3_extF_pos {k : ℕ} (hk : 0 < k) (c : ℝ) (w lam : Fin k → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) (t : ℝ) :
    0 < iteratedDeriv 3 (extF c w lam) t :=
  iteratedDeriv_extF_pos hk c w lam hw hlam 3 (by norm_num) t

/-- An explicit positive lower bound for the third derivative of `extF` on `[-1,1]`. -/
def thirdLower (k : ℕ) (w lam : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, w j * (lam j) ^ 3 * Real.exp (-(lam j))

lemma thirdLower_pos {k : ℕ} (hk : 0 < k) (w lam : Fin k → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) :
    0 < thirdLower k w lam := by
  unfold thirdLower
  refine Finset.sum_pos (fun j _ => ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  have := hw j; have := hlam j
  positivity

lemma thirdLower_le {k : ℕ} (c : ℝ) (w lam : Fin k → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) {t : ℝ} (ht : -1 ≤ t) :
    thirdLower k w lam ≤ iteratedDeriv 3 (extF c w lam) t := by
  rw [iteratedDeriv_extF]
  simp only [show (3 : ℕ) ≠ 0 by norm_num, ite_false, zero_add]
  unfold thirdLower
  refine Finset.sum_le_sum fun j _ => ?_
  have hlj := hlam j
  have hmul : -(lam j) ≤ lam j * t := by
    have := mul_le_mul_of_nonneg_left ht hlj.le
    nlinarith
  have he := Real.exp_le_exp.mpr hmul
  have hw' : 0 ≤ w j * (lam j) ^ 3 := by have := hw j; positivity
  have := mul_le_mul_of_nonneg_left he hw'
  nlinarith

/-- Energy is bounded below uniformly on all configurations (indeed all unit points). -/
def energyLower (k : ℕ) (c : ℝ) (w lam : Fin k → ℝ) : ℝ :=
  (21 : ℝ) * c + ∑ j : Fin k, (21 : ℝ) * w j * Real.exp (-(lam j))

lemma energyLower_le_extF {k : ℕ} (c : ℝ) (w lam : Fin k → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) {X : Points 7} (hX : ∀ i, ‖X i‖ = 1) :
    energyLower k c w lam ≤ Energy (dot (extF c w lam)) X := by
  unfold energyLower
  have hinner : ∀ ⦃i j : Fin 7⦄, i < j → (-1 : ℝ) ≤ ⟪X i, X j⟫ := by
    intro i j hij
    have h := abs_real_inner_le_norm (X i) (X j)
    rw [hX i, hX j, mul_one] at h
    exact (abs_le.mp h).1
  let A : ℝ := ∑ t : Fin k, w t * Real.exp (-(lam t))
  have hEdges (i j : Fin 7) (hij : i < j) :
      A ≤ ∑ t : Fin k, w t * Real.exp (lam t * ⟪X i, X j⟫) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have hlt := hlam t
    have hwpos := hw t
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hinner hij])) hwpos.le
  -- expand both sides as the 21 unordered edges
  have hexpand : Energy (dot (extF c w lam)) X =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        (c + ∑ t : Fin k, w t * Real.exp (lam t * ⟪X i, X j⟫)) := rfl
  rw [hexpand]
  have hsplit : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        (c + ∑ t : Fin k, w t * Real.exp (lam t * ⟪X i, X j⟫))) =
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), c) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        ∑ t : Fin k, w t * Real.exp (lam t * ⟪X i, X j⟫)) := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit]
  have hconst : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), c) = 21 * c := by
    rw [V814.sum_pairs_7 (fun _ _ : Fin 7 => c)]
    ring
  rw [hconst]
  have hleft : (21 : ℝ) * c + ∑ t : Fin k, (21 : ℝ) * w t * Real.exp (-(lam t)) =
      21 * c + 21 * A := by
    congr 1
    rw [show (∑ t : Fin k, (21 : ℝ) * w t * Real.exp (-(lam t))) =
        ∑ t : Fin k, (21 : ℝ) * (w t * Real.exp (-(lam t))) by
          refine Finset.sum_congr rfl fun t _ => by ring]
    rw [Finset.mul_sum]
  rw [hleft]
  have hAedges : (21 : ℝ) * A =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), A := by
    rw [V814.sum_pairs_7 (fun _ _ : Fin 7 => A)]
    ring
  have hsum : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), A) ≤
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        ∑ t : Fin k, w t * Real.exp (lam t * ⟪X i, X j⟫) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    exact hEdges i j (Finset.mem_filter.mp hj).2
  linarith [hsum, hAedges]

lemma energy_shape_eq (F : ℝ → ℝ) {X Y : Points 7} (hs : shape X = shape Y) :
    Energy (dot F) X = Energy (dot F) Y := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp hs
  rw [show X = fun i => Q (Y (σ i)) from funext hQ]
  rw [energy_orth, energy_perm]

lemma energy_designArc_eq (F : ℝ → ℝ) {X : Points 7} {v : ℝ}
    (hs : shape X = shape (designArc v)) :
    Energy (dot F) X = Energy (dot F) (designArc v) :=
  energy_shape_eq F hs

lemma frameError_nonneg (X : Points 7) : 0 ≤ frameError X := by
  unfold frameError
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

/-- Strict energy comparison for mirror-symmetric 2-designs. -/
lemma energy_design2_ge (hM811 : M811) (hM814 : M814) {k : ℕ} (hk : 0 < k)
    (c : ℝ) (w lam : Fin k → ℝ) (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j)
    {X : Points 7} (hc : Configuration X) (hm : mirrorCount X 1) (hd : IsDesign2 X) :
    Energy (dot (extF c w lam)) Pcfg ≤ Energy (dot (extF c w lam)) X ∧
      (Energy (dot (extF c w lam)) X = Energy (dot (extF c w lam)) Pcfg →
        shape X = shape Pcfg) := by
  obtain ⟨v, hv, hs⟩ := (hM811.1 X hc hm).mp hd
  have hEX : Energy (dot (extF c w lam)) X =
      Energy (dot (extF c w lam)) (designArc v) := energy_designArc_eq _ hs
  have hP : Pcfg = designArc 0 := rfl
  have hEP : Energy (dot (extF c w lam)) Pcfg =
      Energy (dot (extF c w lam)) (designArc 0) := rfl
  have hc0 : 0 < thirdLower k w lam := thirdLower_pos hk w lam hw hlam
  have hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      thirdLower k w lam ≤ iteratedDeriv 3 (extF c w lam) t :=
    fun t ht => thirdLower_le c w lam hw hlam ht.1
  constructor
  · rw [hEX, hEP]
    by_cases hv0 : v = 0
    · subst hv0; exact le_rfl
    · have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
      obtain ⟨hgap, hineq⟩ := hM814.2.1 (extF c w lam) (extF_contDiff3 c w lam)
        (thirdLower k w lam) v hc0 hbound hv hvpos
      have hpos : 0 < (thirdLower k w lam)/6 *
          (Sphere.Tasks.moment (designArc v) 3 - Sphere.Tasks.moment (designArc 0) 3) :=
        mul_pos (div_pos hc0 (by norm_num)) hgap
      linarith
  · intro heq
    by_contra hne
    have hv0 : v ≠ 0 := by
      intro hv0; subst hv0
      exact hne (by simpa [Pcfg] using hs)
    have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
    obtain ⟨hgap, hineq⟩ := hM814.2.1 (extF c w lam) (extF_contDiff3 c w lam)
      (thirdLower k w lam) v hc0 hbound hv hvpos
    have hpos : 0 < (thirdLower k w lam)/6 *
        (Sphere.Tasks.moment (designArc v) 3 - Sphere.Tasks.moment (designArc 0) 3) :=
      mul_pos (div_pos hc0 (by norm_num)) hgap
    rw [hEX, hEP] at heq
    linarith

/-- Moment error bound for a fixed-parameter minimizer. -/
lemma penalty_moment_bounds {f : ℝ → ℝ} {k : ℕ} {c : ℝ} {w lam : Fin k → ℝ}
    (hk : 0 < k) (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j)
    (hfeq : ∀ t : ℝ, t < 1 → f t = extF c w lam t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {X : Points 7}
    (hXc : Configuration X) (hXm : mirrorCount X 1)
    (hmin : ∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
      mirrorPenalty f a b X ≤ mirrorPenalty f a b Y) :
    a / 2 * ‖∑ i, X i‖ ^ 2 + b / 2 * frameError X ≤
      Energy (dot (extF c w lam)) Pcfg - energyLower k c w lam := by
  have hPf : mirrorPenalty f a b Pcfg = Energy (dot f) Pcfg := Pcfg_penalty f a b
  have hle : mirrorPenalty f a b X ≤ Energy (dot f) Pcfg := by
    rw [← hPf]
    exact hmin Pcfg Pcfg_config Pcfg_mirrorCount
  have hEXf : Energy (dot f) X = Energy (dot (extF c w lam)) X :=
    energy_eq_extF hfeq hXc
  have hEPf : Energy (dot f) Pcfg = Energy (dot (extF c w lam)) Pcfg :=
    energy_eq_extF hfeq Pcfg_config
  have hlow : energyLower k c w lam ≤ Energy (dot (extF c w lam)) X :=
    energyLower_le_extF c w lam hw hlam hXc.2
  unfold mirrorPenalty at hle
  rw [hEXf, hEPf] at hle
  linarith

end Sphere.Work.M815
