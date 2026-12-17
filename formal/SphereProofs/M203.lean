import SphereTasks.Part2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Separation.Connected

namespace Sphere.Proofs
open Sphere.Tasks
open Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology

namespace M203Proof

variable {n : ℕ} {μ : Measure ℝ} {X Y : Points n}

/- Fatou applies on the ambient space: no uniform bound in the spectral
   parameter is needed, even when the limiting configuration has collisions. -/
theorem extended_lsc (μ : Measure ℝ) :
    LowerSemicontinuous (fun Z : Points n => Extended μ Z) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro Z
  refine le_trans ?_ (lintegral_liminf_le (μ := μ) (u := 𝓝 Z)
    (f := fun W s => ENNReal.ofReal (Energy (dot (expPot s)) W)) ?_)
  · apply lintegral_mono
    intro s
    have h : Continuous (fun W : Points n => Energy (dot (expPot s)) W) := by
      unfold Energy dot expPot
      fun_prop
    exact (ENNReal.tendsto_ofReal (h.tendsto Z)).liminf_eq.ge
  · intro W
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    unfold Energy dot expPot
    fun_prop

theorem exists_closedMin (n : ℕ) (μ : Measure ℝ) : ∃ X : Points n, ClosedMin μ X := by
  have hc : IsCompact {Z : Points n | UnitPoints Z} := by
    simpa only [UnitPoints, mem_sphere_zero_iff_norm] using
      (isCompact_pi_infinite (s := fun _ : Fin n => Metric.sphere (0 : E) 1)
        (fun _ => isCompact_sphere _ _))
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
  have hn : {Z : Points n | UnitPoints Z}.Nonempty :=
    ⟨fun _ => x, fun _ => mem_sphere_zero_iff_norm.mp hx⟩
  obtain ⟨Z, hZ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hn hc
    ((extended_lsc μ).lowerSemicontinuousOn _)
  exact ⟨Z, hZ, isMinOn_iff.mp hmin⟩

/- A nontrivial connected sphere has no isolated points. In particular every
   relative ball contains a point outside any prescribed finite set. -/
theorem fresh {x : E} (hx : ‖x‖ = 1) {ε : ℝ} (hε : 0 < ε)
    {T : Set E} (hT : T.Finite) : ∃ y : E, ‖y‖ = 1 ∧ dist y x < ε ∧ y ∉ T := by
  let S := Metric.sphere (0 : E) 1
  let p : S := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  have hr : 1 < Module.rank ℝ E :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [E])
  have : ConnectedSpace S := Subtype.connectedSpace (isConnected_sphere hr _ zero_le_one)
  have : Nontrivial S := by
    refine ⟨⟨p, ⟨-x, mem_sphere_zero_iff_norm.mpr (by rwa [norm_neg])⟩, ?_⟩⟩
    intro he
    have hneg : x = -x := congrArg Subtype.val he
    have h2 := congrArg (fun y => ⟪x, y⟫) hneg
    norm_num [inner_neg_right, hx] at h2
  have hi := infinite_of_mem_nhds p (Metric.ball_mem_nhds p hε)
  obtain ⟨q, hq, hqt⟩ := hi.exists_notMem_finite
    (hT.preimage (f := fun q : S => q.val) Subtype.val_injective.injOn)
  exact ⟨q.val, mem_sphere_zero_iff_norm.mp q.property, hq, hqt⟩

theorem perturb (hX : UnitPoints X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : Points n, Configuration Z ∧ ∀ i, dist (Z i) (X i) < ε := by
  induction n with
  | zero => exact ⟨X, ⟨Function.injective_of_subsingleton _, hX⟩, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Z, hZ, hd⟩ := ih (X := fun i => X i.succ) (fun i => hX i.succ)
    obtain ⟨y, hy, hdy, hf⟩ := fresh (hX 0) hε (Set.finite_range Z)
    refine ⟨Fin.cons y Z, ⟨Fin.cons_injective_of_injective hf hZ.1, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using hZ.2 i
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hdy
      | succ i => simpa using hd i

theorem dense_config (hX : UnitPoints X) :
    X ∈ closure {Z : Points n | Configuration Z} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨Z, hZ, hd⟩ := perturb hX hε
  exact ⟨Z, hZ, by rw [dist_comm]; exact (dist_pi_lt_iff hε).mpr hd⟩

/- Keep the endpoint in ℝ≥0∞. It need not be finite under PosMeasure. -/
noncomputable def edge (μ : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (expPot s t) ∂μ

theorem ofReal_energy (Z : Points n) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    ENNReal.ofReal (Energy (dot f) Z) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), ENNReal.ofReal (f ⟪Z i, Z j⟫) := by
  unfold Energy dot
  rw [ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun j _ => hf _
  · exact fun i _ => Finset.sum_nonneg fun j _ => hf _

theorem extended_eq_sum (μ : Measure ℝ) (Z : Points n) :
    Extended μ Z = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), edge μ ⟪Z i, Z j⟫ := by
  have he (s : ℝ) : ∀ t, 0 ≤ expPot s t := fun _ => (Real.exp_pos _).le
  have hm (t : ℝ) : Measurable (fun s => ENNReal.ofReal (expPot s t)) := by
    apply Measurable.ennreal_ofReal
    unfold expPot
    fun_prop
  unfold Extended
  simp_rw [fun s => ofReal_energy Z (he s)]
  rw [lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun j _ => hm _
  · intro i _
    exact Finset.measurable_sum _ fun j _ => hm _

theorem laplace_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ Laplace μ t :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem extended_eq (hμ : PosMeasure μ) (hX : Configuration X) :
    Extended μ X = ENNReal.ofReal (Energy (dot (Laplace μ)) X) := by
  rw [extended_eq_sum, ofReal_energy X (laplace_nonneg μ)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hlt := (inner_lt_one_iff_real_of_norm_eq_one (hX.2 i) (hX.2 j)).mpr
    (hX.1.ne (Finset.mem_filter.mp hj).2.ne)
  exact (ofReal_integral_eq_lintegral_ofReal (hμ.2.2 _ hlt)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm

theorem collision_bound (hY : UnitPoints Y) (hinj : ¬ Function.Injective Y) :
    edge μ 1 ≤ Extended μ Y := by
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hinj
  obtain ⟨a, b, hab, heq⟩ : ∃ a b, a < b ∧ Y a = Y b := by
    rcases hne.lt_or_gt with hij | hji
    · exact ⟨i, j, hij, he⟩
    · exact ⟨j, i, hji, he.symm⟩
  have hone : ⟪Y a, Y b⟫ = 1 := by
    rw [heq]
    exact inner_self_eq_one_of_norm_eq_one (hY b)
  rw [extended_eq_sum, ← hone]
  refine le_trans ?_ (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ a))
  exact Finset.single_le_sum_of_canonicallyOrdered (f := fun j => edge μ ⟪Y a, Y j⟫)
    (s := Finset.univ.filter (fun j => a < j)) (i := b)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)

/- When a collision has finite energy, the endpoint controls every edge
   simultaneously. Only positive spectral parameters matter almost everywhere. -/
theorem continuousOn_edge (hμ : PosMeasure μ) (hf : edge μ 1 ≠ ∞) :
    ContinuousOn (edge μ) (Set.Iic 1) := by
  have hs : ∀ᵐ s ∂μ, 0 < s := by
    rw [ae_iff]
    simpa only [not_lt, Set.Iic] using hμ.2.1
  intro t _
  refine tendsto_lintegral_filter_of_dominated_convergence
    (F := fun u s => ENNReal.ofReal (expPot s u))
    (f := fun s => ENNReal.ofReal (expPot s t))
    (fun s => ENNReal.ofReal (expPot s 1)) ?_ ?_ hf ?_
  · refine Eventually.of_forall fun u => ?_
    apply Measurable.ennreal_ofReal
    unfold expPot
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [hs] with s hpos
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hpos.le))
  · refine Eventually.of_forall fun s => ?_
    have hc : Continuous (expPot s) := by unfold expPot; fun_prop
    exact ENNReal.tendsto_ofReal ((hc.tendsto t).mono_left nhdsWithin_le_nhds)

theorem extended_continuousOn (hμ : PosMeasure μ) (hf : edge μ 1 ≠ ∞) :
    ContinuousOn (fun Z : Points n => Extended μ Z) {Z | UnitPoints Z} := by
  simp_rw [extended_eq_sum]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  exact (continuousOn_edge hμ hf).comp'
    (((continuous_apply i).inner (continuous_apply j)).continuousOn)
    (fun Z hZ => real_inner_le_one_of_norm_eq_one (hZ i) (hZ j))

theorem compare_closed (hμ : PosMeasure μ)
    (h : ∀ Z : Points n, Configuration Z → Extended μ X ≤ Extended μ Z)
    (hY : UnitPoints Y) : Extended μ X ≤ Extended μ Y := by
  by_cases hinj : Function.Injective Y
  · exact h Y ⟨hinj, hY⟩
  by_cases hf : edge μ 1 = ∞
  · exact le_trans (by rw [hf]; exact le_top) (collision_bound hY hinj)
  have hcl := dense_config hY
  have : (𝓝[{Z : Points n | Configuration Z}] Y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hc := ((extended_continuousOn hμ hf) Y hY).mono
    (show {Z : Points n | Configuration Z} ⊆ {Z | UnitPoints Z} from fun _ hZ => hZ.2)
  exact ge_of_tendsto hc.tendsto (eventually_mem_nhdsWithin.mono h)

end M203Proof

open M203Proof in
theorem verifiedM203 : M203 := by
  intro n _ μ hμ
  refine ⟨exists_closedMin n μ, fun X hX => ⟨extended_eq hμ hX, ?_⟩⟩
  constructor
  · intro h
    refine ⟨hX, fun Y hY => ?_⟩
    have hle := h.2 Y hY.2
    rw [extended_eq hμ hX, extended_eq hμ hY] at hle
    refine (ENNReal.ofReal_le_ofReal_iff ?_).mp hle
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => laplace_nonneg μ _
  · intro h
    refine ⟨hX.2, fun Y hY => compare_closed hμ ?_ hY⟩
    intro Z hZ
    rw [extended_eq hμ hX, extended_eq hμ hZ]
    exact ENNReal.ofReal_le_ofReal (h.2 Z hZ)

end Sphere.Proofs
