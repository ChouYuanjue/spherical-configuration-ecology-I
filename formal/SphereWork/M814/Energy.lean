import SphereWork.M814.Taylor
import SphereTasks.Part1B
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Work.M814
open Sphere Sphere.Tasks

private abbrev ij (p : Fin (7*7)) : Fin 7 × Fin 7 := finProdFinEquiv.symm p
private def weight (p : Fin (7*7)) : ℝ := if (ij p).1 < (ij p).2 then 1 else 0
private def node (X : Points 7) (p : Fin (7*7)) : ℝ := ⟪X (ij p).1, X (ij p).2⟫
private def signw : Fin (49+49) → ℝ := Fin.addCases weight (-weight)
private def nodes (X Y : Points 7) : Fin (49+49) → ℝ := Fin.addCases (node X) (node Y)

private lemma edge_sum (X : Points 7) (F : ℝ → ℝ) :
    ∑ i, weight i * F (node X i) = Energy (dot F) X := by
  rw [← finProdFinEquiv.sum_comp]
  unfold Energy dot
  simp [weight,node,ij,Fintype.sum_prod_type,Finset.sum_filter]

private lemma signed_energy (X Y : Points 7) (F : ℝ → ℝ) :
    ∑ i, signw i * F (nodes X Y i) = Energy (dot F) X - Energy (dot F) Y := by
  rw [Fin.sum_univ_add]
  simp only [signw, nodes, Fin.addCases_left, Fin.addCases_right, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib,sub_eq_add_neg]
  exact congrArg₂ (fun a b : ℝ => a + -b) (edge_sum X F) (edge_sum Y F)

private lemma unit_target (X : Points 7) (hX : Configuration X) (p : Fin (7*7)) :
    node X p ∈ Set.Icc (-1 : ℝ) 1 := by
  have hb := abs_real_inner_le_norm (X (ij p).1) (X (ij p).2)
  rw [hX.2, hX.2, one_mul] at hb
  exact abs_le.mp hb

private lemma zero_frame (X : Points 7) (h : IsDesign2 X) : frameError X = 0 := by
  unfold frameError
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rw [h.2 a b]
  norm_num

private lemma low_moments (h122 : M122) (X Y : Points 7) (hcX : Configuration X)
    (hcY : Configuration Y) (hX : IsDesign2 X) (hY : IsDesign2 Y) :
    moment X 1 = moment Y 1 ∧ moment X 2 = moment Y 2 := by
  have hx := h122 7 X hcX.2
  have hy := h122 7 Y hcY.2
  have a := hx.1; have b := hy.1
  rw [hX.1,norm_zero] at a
  rw [hY.1,norm_zero] at b
  have c := hx.2; have d := hy.2
  rw [zero_frame X hX] at c; rw [zero_frame Y hY] at d
  constructor <;> linarith

private lemma shifted_one (X : Points 7) :
    Energy (dot (fun x : ℝ => x - (-1))) X =
      moment X 1 + Energy (dot (fun _ : ℝ => 1)) X := by
  simp [Energy, dot, moment, Finset.sum_add_distrib]

private lemma shifted_two (X : Points 7) :
    Energy (dot (fun x : ℝ => (x - (-1))^2)) X =
      moment X 2 + 2*moment X 1 + Energy (dot (fun _ : ℝ => 1)) X := by
  have h (x : ℝ) : (x - (-1))^2 = x^2+2*x+1 := by ring
  simp only [Energy,dot,moment,h,Finset.sum_add_distrib,Finset.mul_sum,pow_one]

lemma arc_energy_bound (h811 : M811) (h812 : M812) (h813 : M813) (h403 : M403)
    (h122 : M122) (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (c v : ℝ)
    (hd : ∀ t ∈ Set.Icc (-1:ℝ) 1, c ≤ iteratedDeriv 3 f t) (hv : arcRange v) :
    c/6*(moment (designArc v) 3-moment (designArc 0) 3) ≤
      Energy (dot f) (designArc v) - Energy (dot f) (designArc 0) := by
  let X := designArc v
  let Y := designArc 0
  have hr : arcRange 0 := ⟨le_rfl, by positivity⟩
  have hx := h811.2.1 v hv
  have hy := h811.2.1 0 hr
  obtain ⟨hm1,hm2⟩ := low_moments h122 X Y hx.1 hy.1 hx.2 hy.2
  have ht : ∀ i, nodes X Y i ∈ Set.Icc (-1:ℝ) 1 := by
    intro i
    refine Fin.addCases (motive := fun i : Fin (49+49) => nodes X Y i ∈ Set.Icc (-1:ℝ) 1) (fun j => ?_) (fun j => ?_) i
    · rw [nodes, Fin.addCases_left]; exact unit_target X hx.1 j
    · rw [nodes, Fin.addCases_right]; exact unit_target Y hy.1 j
  have hcan : ∀ j ∈ Finset.range 3, (∑ i,signw i*(nodes X Y i - (-1))^j)=0 := by
    intro j hj
    rw [signed_energy X Y (fun t => (t - (-1))^j)]
    have hlt := Finset.mem_range.mp hj
    interval_cases j
    · simp [Energy,dot]
    · simp only [pow_one,shifted_one,hm1]
      simp [Energy,dot]
    · rw [shifted_two,shifted_two,hm1,hm2]
      simp [Energy,dot]
  have htr : ∀ u ∈ Set.Icc (-1:ℝ) 1, 0 ≤ truncPower signw (nodes X Y) 2 u := by
    intro u _
    rw [truncPower,signed_energy X Y (fun t => (max 0 (t-u))^2)]
    exact sub_nonneg.mpr (truncation_compare h812 h813 hv u)
  let g : ℝ → ℝ := fun t => f t - c/6*t^3
  have hpow : ContDiff ℝ 3 (fun t : ℝ => t^3) := by fun_prop
  have hg : ContDiff ℝ 3 g := by dsimp [g]; fun_prop
  have hgd : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ iteratedDeriv 3 g t := by
    intro t ht'
    dsimp [g]
    rw [iteratedDeriv_fun_sub hf.contDiffAt ((contDiff_const.mul hpow).contDiffAt),
      iteratedDeriv_const_mul (c/6) hpow.contDiffAt,iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
    linarith [hd t ht']
  have H := signed_taylor_nonneg h403 signw (nodes X Y) ht hcan htr hg hgd
  rw [signed_energy] at H
  have hgE (Z : Points 7) : Energy (dot g) Z =
      Energy (dot f) Z - c/6*moment Z 3 := by
    simp [Energy,dot,g,moment,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [hgE,hgE] at H
  change c/6*(moment X 3-moment Y 3) ≤ Energy (dot f) X - Energy (dot f) Y
  linarith

end Sphere.Work.M814
