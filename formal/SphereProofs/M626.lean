import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import SphereTasks.Part6
import SphereFinite
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace M626
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {μ : Measure ℝ} {X Y : Points 7}

private def kernel (L c k d : ℝ) :=
  2/d + k * Real.exp (2-d) + (c/L^5) * Real.exp (L*(1-d/2-pentCos))
private def seqD (L c k : ℝ) (m : ℕ) (d : ℝ) :=
  (-1:ℝ)^m * (2*(m.factorial : ℝ)/d^(m+1) + k*Real.exp (2-d) +
    (c/L^5)*(L/2)^m*Real.exp (L*(1-d/2-pentCos)))

private theorem adm {L c k : ℝ} (hL : 0 < L) (hc : 0 < c) (hk : 0 < k) :
    Admissible (kernel L c k) := by
  rw [admissible_iff_sequence]
  refine ⟨⟨1,2,by norm_num,by norm_num,ne_of_gt ?_⟩,seqD L c k,?_,fun m d hd => ⟨?_,?_⟩⟩
  · unfold kernel
    refine add_lt_add (add_lt_add (by norm_num)
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) hk)) ?_
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left (by linarith) hL)) (by positivity)
  · funext d
    simp [seqD,kernel]
  · have h₁ := (hasDerivAt_const d (2 * (m.factorial:ℝ))).div
      ((hasDerivAt_id' d).pow (m+1)) (by simp [hd.ne'])
    have h₂ := ((hasDerivAt_id' d).const_sub 2).exp.const_mul k
    have h₃ := (((((hasDerivAt_id' d).div_const 2).const_sub 1).sub_const pentCos).const_mul L).exp.const_mul
      ((c/L^5)*(L/2)^m)
    unfold seqD
    convert ((h₁.fun_add h₂).fun_add h₃).const_mul ((-1:ℝ)^m) using 1
    rw [Nat.factorial_succ]
    push_cast
    simp only [Pi.pow_apply,pow_succ]
    field_simp
    ring
  · rw [seqD,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
    positivity

private theorem spec {L c η : ℝ} (hL : 0 < L) (hc : 0 < c) (hk : 0 < balancePent L c+η) :
    Spectrum (tunedPent L c η) := by
  refine ⟨kernel L c (balancePent L c+η),adm hL hc hk,0,fun t ht => ?_⟩
  unfold tunedPent steepPent invOne kernel
  rw [show 1 - (2-2*t)/2 = t by ring,show 2-(2-2*t) = 2*t by ring,
    add_zero,show 2-2*t = 2*(1-t) by ring]
  rw [show 2/(2*(1-t)) = 1/(1-t) by simp only [div_eq_mul_inv,mul_inv_rev];ring]
  ring

private theorem type (hx : Configuration X) (ht : Trivial X) :
    HasType X C1 [1,1,1,1,1,1,1] := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E,ht⟩,?_⟩
  have ho (a : E) : orbit (FullGroup X) a = {a} := by
    rw [show FullGroup X = {id} from ht]
    ext b
    simp [orbit,eq_comm]
  refine ⟨X,?_,?_⟩
  · intro i
    refine ⟨Set.mem_range_self _,?_⟩
    rw [ho,Set.ncard_singleton]
    change Fin 7 at i
    fin_cases i <;> rfl
  · rintro _ ⟨i,rfl⟩
    refine ⟨i,by simp [ho],?_⟩
    intro j hj
    rw [ho] at hj
    exact (hx.1 hj).symm

/-- The shift of every edge contributes the same constant on a fixed vertex set. -/
private theorem shift {n : ℕ} {X : Points n} {K : E → E → ℝ} {f : ℝ → ℝ} (c : ℝ)
    (h : ∀ Y : Points n, Configuration Y → ∀ i j, i < j →
      f ⟪Y i,Y j⟫ = c + K (Y i) (Y j)) :
    Minimum (dot f) X ↔ Minimum K X := by
  let C := ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c
  have eq (Y : Points n) (hy : Configuration Y) :
      Energy (dot f) Y = C + Energy K Y := by
    unfold Energy C
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => h Y hy i j (Finset.mem_filter.mp hj).2
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨hx,fun Y hy => ?_⟩
    simpa only [eq X hx, eq Y hy, add_le_add_iff_left] using hm Y hy
  · rintro ⟨hx,hm⟩
    refine ⟨hx,fun Y hy => ?_⟩
    rw [eq X hx, eq Y hy]
    exact add_le_add_right (hm Y hy) _

private theorem inner_lt {n : ℕ} {Y : Points n} (hy : Configuration Y) {i j : Fin n} (hij : i < j) :
    ⟪Y i,Y j⟫ < 1 := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij.ne)))
  rw [norm_sub_sq_real, hy.2 i, hy.2 j] at hp
  linarith

private theorem finite_mass (hμ : PosMeasure μ) : IsFiniteMeasure μ := by
  have hi : Integrable (fun _ => (1 : ℝ)) μ := by
    simpa [expPot] using hμ.2.2 0 zero_lt_one
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

/-- All missing support points are covered by a countable family of null opens. -/
private theorem supported (hμ : PosMeasure μ) : ∀ᵐ x ∂μ, x ∈ SupportPos μ := by
  obtain ⟨B,hct,_,hB⟩ := TopologicalSpace.exists_countable_basis ℝ
  let N := {U ∈ B | μ U = 0}
  have hnull : μ (⋃ U ∈ N, U) = 0 :=
    (measure_biUnion_null_iff (hct.mono (show N ⊆ B from fun _ h => h.1))).mpr fun _ h => h.2
  have hpos : ∀ᵐ x ∂μ, 0 < x := by
    rw [ae_iff]
    simpa only [not_lt,Set.Iic] using hμ.2.1
  have hout : ∀ᵐ x ∂μ, x ∉ ⋃ U ∈ N, U := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hnull
  filter_upwards [hpos,hout] with x hx ho
  refine ⟨hx,?_⟩
  intro r hr hz
  obtain ⟨U,hU,hxU,hs⟩ :=
    hB.exists_subset_of_mem_open (Metric.mem_ball_self hr) Metric.isOpen_ball
  exact ho (Set.mem_iUnion₂.mpr ⟨U,⟨hU,measure_mono_null hs hz⟩,hxU⟩)

private theorem enumerate {m : ℕ} (hμ : PosMeasure μ) (h : ¬ AtLeastNodes μ (m+1)) :
    ∃ k : ℕ, ∃ a : Fin k → ℝ, 0 < k ∧ k ≤ m ∧ (AtLeastNodes μ m → k = m) ∧
      Function.Injective a ∧ (∀ i, a i ∈ SupportPos μ) ∧ ∀ᵐ x ∂μ, x ∈ Set.range a := by
  classical
  let k := Nat.findGreatest (AtLeastNodes μ) m
  have hk : k ≤ m := Nat.findGreatest_le m
  have hz : AtLeastNodes μ 0 :=
    ⟨fun _ => 1,Function.injective_of_subsingleton _,fun i => i.elim0⟩
  obtain ⟨a,ha,hs⟩ := Nat.findGreatest_spec (Nat.zero_le m) hz
  have hf : ∀ᵐ x ∂μ, x ∈ Set.range a := by
    filter_upwards [supported hμ] with x hx
    by_contra hne
    have hn : AtLeastNodes μ (k+1) := by
      refine ⟨Fin.cons x a,Fin.cons_injective_iff.mpr ⟨hne,ha⟩,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => exact hs i
    rcases hk.eq_or_lt with he|hl
    · exact h (he ▸ hn)
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hl hn
  have _ : (ae μ).NeBot := ae_neBot.mpr hμ.1
  obtain ⟨_,i,_⟩ := hf.exists
  exact ⟨k,a,Nat.zero_lt_of_lt i.isLt,hk,
    fun hm => hk.antisymm (Nat.le_findGreatest le_rfl hm),ha,hs,hf⟩


-- Exact representation of the measure is unnecessary: the pole at
-- the endpoint already forces infinite support and excludes collisions.
private theorem endpoint {L k η : ℝ} (hL : 0 < L) (hk : 0 < k) (hη : 0 < balancePent L k+η) (hμ : PosMeasure μ) {c : ℝ}
    (hf : ∀ t,t < 1 → tunedPent L k η t = c + Laplace μ t) :
    ¬ Integrable (fun s => expPot s 1) μ := by
  intro hi
  let M := |c| + |Laplace μ 1| + 1
  have hM : 0 < M := by unfold M;positivity
  let t := 1 - M⁻¹
  have ht : t < 1 := sub_lt_self _ (inv_pos.mpr hM)
  have hb : Laplace μ t ≤ Laplace μ 1 :=
    integral_mono_ae (hμ.2.2 t ht) hi ((supported hμ).mono fun s hs =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le hs.1.le))
  have he := hf _ ht
  rw [tunedPent,invOne,show 1-t = M⁻¹ by unfold t;ring,one_div,inv_inv] at he
  unfold M at he
  linarith [le_abs_self c, le_abs_self (Laplace μ 1),mul_pos hη (Real.exp_pos (2*t)),
    mul_pos hk (show 0 < steepPent L t by unfold steepPent; positivity)]

private theorem many_nodes (hμ : PosMeasure μ)
    (hi : ¬ Integrable (fun s => expPot s 1) μ) (m : ℕ) : AtLeastNodes μ (m+1) := by
  by_contra hn
  obtain ⟨k,a,_,_,_,_,_,ha⟩ := enumerate hμ hn
  have : IsFiniteMeasure μ := finite_mass hμ
  obtain ⟨B,hB⟩ := (Set.finite_range a).bddAbove
  apply hi
  refine (integrable_const (Real.exp B)).mono'
    (show Continuous (fun s => expPot s 1) by unfold expPot;fun_prop).aestronglyMeasurable ?_
  filter_upwards [ha] with s hs
  rw [expPot,mul_one,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (hB hs)

private theorem edge_le {U : ℝ → ℝ} (h : ∀ t, 0 ≤ U t)
    (Y : Points n) (i j : Fin n) (hij : i < j) :
    U ⟪Y i,Y j⟫ ≤ Energy (dot U) Y := by
  let A (l : Fin n) := Finset.univ.filter (fun j => l < j)
  calc
    U ⟪Y i,Y j⟫ ≤ ∑ k ∈ A i, U ⟪Y i,Y k⟫ :=
      Finset.single_le_sum (fun _ _ => h _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
    _ ≤ ∑ l, ∑ k ∈ A l, U ⟪Y l,Y k⟫ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => h _) (Finset.mem_univ i)

private theorem no_collision (hi : ¬ Integrable (fun s => expPot s 1) μ)
    (hy : UnitPoints Y) (he : Extended μ Y < ∞) : Configuration Y := by
  have sep (i j : Fin 7) (hij : i < j) (heq : Y i = Y j) : False := by
    apply hi
    refine ⟨(show Continuous (fun s => expPot s 1) by unfold expPot;fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr
        (lt_of_le_of_lt ?_ he)⟩
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    have h := edge_le (U := expPot s) (fun _ => (Real.exp_pos _).le) Y i j hij
    rwa [heq,real_inner_self_eq_norm_sq,hy,one_pow] at h
  refine ⟨fun i j heq => ?_,hy⟩
  rcases lt_trichotomy i j with h|h|h
  · exact (sep i j h heq).elim
  · exact h
  · exact (sep j i h heq.symm).elim


end

end M626

theorem verifiedM626 (hM625 : M625) (hM212 : M212) (hM503 : M503) (hM128 : M128) (hM203 : M203) (hM201 : M201) (hM211 : M211) : M626 := by
  obtain ⟨L,k,η,X,hL,hk,hη,hx,_,hs⟩ := hM625
  have hspec := M626.spec hL hk hη
  have hrank := hM128 7 (Or.inl rfl) X ((hM211.2 7 X).mpr ⟨_,hspec,hx.1⟩)
  obtain ⟨ht,hr⟩ := (hM503 7 X hx.1.1 hrank).2 (by rw [hs];decide)
  have hg := M626.type hx.1.1 ht
  obtain ⟨μ,c,hμ,he⟩ := (hM201 _).mp hspec
  have hi := M626.endpoint hL hk hη hμ he
  have hclosed := (hM203 7 (by decide) μ hμ).2
  have hm (Y : Points 7) (hy : Configuration Y) :
      Minimum (dot (tunedPent L k η)) Y ↔ ClosedMin μ Y :=
    (M626.shift (f := tunedPent L k η) (K := dot (Laplace μ)) c
      (fun _ hz _ _ hij => he _ (M626.inner_lt hz hij))).trans (hclosed Y hy).2.symm
  have hfinite (Y : Points 7) (hy : ClosedMin μ Y) : Configuration Y := by
    apply M626.no_collision hi hy.1
    exact lt_of_le_of_lt (hy.2 X hx.1.1.2)
      (by rw [(hclosed X hx.1.1).1];exact ENNReal.ofReal_lt_top)
  have hfull (Y : Points 7) (hy : ClosedMin μ Y) : Configuration Y ∧ FullRank Y := by
    have hY := hfinite Y hy
    exact ⟨hY,hM128 7 (Or.inl rfl) Y ((hM211.2 7 Y).mpr
      ⟨_,hspec,(hm Y hY).mpr hy⟩)⟩
  obtain ⟨w,u,hp,hmin,_,hall⟩ := hM212 7 X μ (by decide) hx.1.1 hμ
    ((hm X hx.1.1).mp hx.1) (M626.many_nodes hμ hi _) hfull
  refine ⟨mixture w u,X,_,⟨hp.1,w,u,0,hp.2.2,fun _ _ => (zero_add _).symm⟩,hs.le,
    ⟨hmin,fun Y hy => ?_⟩,(hall X hmin).2.2,hg,hs,hr⟩
  exact hx.2 _ ((hm Y hy.1).mpr (hall Y hy).1)

end Sphere.Proofs
