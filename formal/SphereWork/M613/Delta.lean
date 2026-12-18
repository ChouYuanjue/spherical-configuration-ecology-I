import SphereWork.M613.ShiftRec
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Filter
open scoped RealInnerProductSpace BigOperators Topology

def jetGap (U V : ℝ → Points 7) (n : ℕ) : Points 7 := jetPoint U n - jetPoint V n

def edgeExtra (C S : Points 7) (i j : Fin 7) : ℝ :=
  ⟪S i,C j⟫ + ⟪C i,S j⟫ -
    (⟪C i,S i⟫+⟪C j,S j⟫)*⟪bipyramid i,bipyramid j⟫

structure ChartGap (P Q : ℝ → Points 7) (C S T : Points 7) : Prop where
  base : jetPoint Q 0 = bipyramid
  linear : jetPoint Q 1 = (2:ℝ) • C
  low : ∀ n ≤ 2, jetPoint P n = jetPoint Q n
  cubic : ∀ i, jetPoint P 3 i = jetPoint Q 3 i + (2:ℝ) • S i
  quartic : ∀ i, jetPoint P 4 i =
    jetPoint Q 4 i + (2:ℝ) • T i - (4*⟪C i,S i⟫) • bipyramid i

private theorem chartCubicChange (b c d e e' f f' : E) (L M N N' : ℝ) :
    chartModel b c d e f L M N 3 =
      chartModel b c d e' f' L M N' 3 + (2:ℝ) • (e-e') := by
  apply PiLp.ext
  intro a
  simp only [chartModel,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem chartQuarticChange (b c d e e' f f' : E) (L M : ℝ) :
    chartModel b c d e f L M (2*⟪c,e⟫+⟪d,d⟫) 4 =
      chartModel b c d e' f' L M (2*⟪c,e'⟫+⟪d,d⟫) 4 +
        (2:ℝ) • (f-f') - (4*⟪c,e-e'⟫) • b := by
  apply PiLp.ext
  intro a
  simp only [chartModel,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,inner_sub_right]
  ring

private def chartFromJets (b c d e f : E) (n : ℕ) : E :=
  chartModel b c d e f ⟪c,c⟫ (2*⟪c,d⟫) (2*⟪c,e⟫+⟪d,d⟫) n

private theorem chartJet_repr {U : ℝ → Points 7} (hU : pointSmooth U) (h0 : U 0 = 0)
    (i : Fin 7) (n : ℕ) (hn : n ≤ 4) :
    jetPoint (rawChart U) n i = chartFromJets (bipyramid i) (jetPoint U 1 i)
      (jetPoint U 2 i) (jetPoint U 3 i) (jetPoint U 4 i) n :=
  rawJet hU h0 i n hn

private theorem chartJet_moved {U V : ℝ → Points 7} (hU : pointSmooth U) (h0 : U 0 = 0)
    (h1 : jetPoint U 1 = jetPoint V 1) (h2 : jetPoint U 2 = jetPoint V 2)
    (i : Fin 7) (n : ℕ) (hn : n ≤ 4) :
    jetPoint (rawChart U) n i = chartFromJets (bipyramid i) (jetPoint V 1 i)
      (jetPoint V 2 i) (jetPoint U 3 i) (jetPoint U 4 i) n :=
  (chartJet_repr hU h0 i n hn).trans
    (congrArg₂ (fun c d => chartFromJets (bipyramid i) c d (jetPoint U 3 i) (jetPoint U 4 i) n)
      (congrFun h1 i) (congrFun h2 i))

private theorem chartFromJets_low (b c d e e' f f' : E) (n : ℕ) (hn : n ≤ 2) :
    chartFromJets b c d e f n = chartFromJets b c d e' f' n := by
  interval_cases n <;> rfl

private theorem chartOut_zero {V : ℝ → Points 7} (hV : pointSmooth V) (g0 : V 0 = 0) :
    jetPoint (rawChart V) 0 = bipyramid := by
  funext i
  exact (chartJet_repr hV g0 i 0 (by decide)).trans rfl

private theorem chartOut_linear {V : ℝ → Points 7} (hV : pointSmooth V) (g0 : V 0 = 0) :
    jetPoint (rawChart V) 1 = (2:ℝ) • jetPoint V 1 := by
  funext i
  exact (chartJet_repr hV g0 i 1 (by decide)).trans rfl

private theorem chartGap_low {U V : ℝ → Points 7} (hU : pointSmooth U) (hV : pointSmooth V)
    (h0 : U 0 = 0) (g0 : V 0 = 0)
    (h1 : jetPoint U 1 = jetPoint V 1) (h2 : jetPoint U 2 = jetPoint V 2)
    (n : ℕ) (hn : n ≤ 2) :
    jetPoint (rawChart U) n = jetPoint (rawChart V) n := by
  funext i
  have hn' : n ≤ 4 := by omega
  exact (chartJet_moved hU h0 h1 h2 i n hn').trans
    ((chartFromJets_low _ _ _ (jetPoint U 3 i) (jetPoint V 3 i)
      (jetPoint U 4 i) (jetPoint V 4 i) n hn).trans (chartJet_repr hV g0 i n hn').symm)

private theorem chartGap_cubic {U V : ℝ → Points 7} (hU : pointSmooth U) (hV : pointSmooth V)
    (h0 : U 0 = 0) (g0 : V 0 = 0)
    (h1 : jetPoint U 1 = jetPoint V 1) (h2 : jetPoint U 2 = jetPoint V 2) (i : Fin 7) :
    jetPoint (rawChart U) 3 i =
      jetPoint (rawChart V) 3 i + (2:ℝ) • jetGap U V 3 i := by
  let b := bipyramid i
  let c := jetPoint V 1 i
  let d := jetPoint V 2 i
  let e := jetPoint U 3 i
  let e' := jetPoint V 3 i
  let f := jetPoint U 4 i
  let f' := jetPoint V 4 i
  have h : chartFromJets b c d e f 3 =
      chartFromJets b c d e' f' 3 + (2:ℝ) • (e-e') :=
    chartCubicChange b c d e e' f f' ⟪c,c⟫ (2*⟪c,d⟫)
      (2*⟪c,e⟫+⟪d,d⟫) (2*⟪c,e'⟫+⟪d,d⟫)
  exact (chartJet_moved hU h0 h1 h2 i 3 (by decide)).trans
    (h.trans (congrArg (fun z : E => z+(2:ℝ) • (e-e')) (chartJet_repr hV g0 i 3 (by decide)).symm))

private theorem chartGap_quartic {U V : ℝ → Points 7} (hU : pointSmooth U) (hV : pointSmooth V)
    (h0 : U 0 = 0) (g0 : V 0 = 0)
    (h1 : jetPoint U 1 = jetPoint V 1) (h2 : jetPoint U 2 = jetPoint V 2) (i : Fin 7) :
    jetPoint (rawChart U) 4 i = jetPoint (rawChart V) 4 i +
      (2:ℝ) • jetGap U V 4 i - (4*⟪jetPoint V 1 i,jetGap U V 3 i⟫) • bipyramid i := by
  let b := bipyramid i
  let c := jetPoint V 1 i
  let d := jetPoint V 2 i
  let e := jetPoint U 3 i
  let e' := jetPoint V 3 i
  let f := jetPoint U 4 i
  let f' := jetPoint V 4 i
  have h : chartFromJets b c d e f 4 =
      chartFromJets b c d e' f' 4 + (2:ℝ) • (f-f') - (4*⟪c,e-e'⟫) • b :=
    chartQuarticChange b c d e e' f f' ⟪c,c⟫ (2*⟪c,d⟫)
  exact (chartJet_moved hU h0 h1 h2 i 4 (by decide)).trans
    (h.trans (congrArg (fun z : E => z+(2:ℝ) • (f-f')-(4*⟪c,e-e'⟫) • b)
      (chartJet_repr hV g0 i 4 (by decide)).symm))

theorem chartGap {U V : ℝ → Points 7} (hU : pointSmooth U) (hV : pointSmooth V)
    (h0 : U 0 = 0) (g0 : V 0 = 0)
    (h1 : jetPoint U 1 = jetPoint V 1) (h2 : jetPoint U 2 = jetPoint V 2) :
    ChartGap (rawChart U) (rawChart V) (jetPoint V 1) (jetGap U V 3) (jetGap U V 4) :=
  ⟨chartOut_zero hV g0,chartOut_linear hV g0,chartGap_low hU hV h0 g0 h1 h2,
    chartGap_cubic hU hV h0 g0 h1 h2,chartGap_quartic hU hV h0 g0 h1 h2⟩

def alongDot (P : ℝ → Points 7) (i j : Fin 7) (r : ℝ) : ℝ := ⟪P r i,P r j⟫

theorem dotGapLow {P Q : ℝ → Points 7} {C S T : Points 7}
    (hP : pointSmooth P) (hQ : pointSmooth Q) (h : ChartGap P Q C S T)
    (i j : Fin 7) (k : ℕ) (hk : k ≤ 2) :
    coeff (alongDot P i j) k = coeff (alongDot Q i j) k := by
  unfold alongDot
  rw [coeffInner hP hP i j k (by omega),coeffInner hQ hQ i j k (by omega)]
  apply Finset.sum_congr rfl
  intro n hn
  have hh := Finset.mem_range.mp hn
  rw [h.low n (by omega),h.low (k-n) (by omega)]

theorem dotGapThree {P Q : ℝ → Points 7} {C S T : Points 7}
    (hP : pointSmooth P) (hQ : pointSmooth Q) (h : ChartGap P Q C S T)
    (i j : Fin 7) :
    coeff (alongDot P i j) 3 = coeff (alongDot Q i j) 3 + 2*edgeD bipyramid S i j := by
  unfold alongDot
  rw [coeffInner hP hP i j 3 (by decide),coeffInner hQ hQ i j 3 (by decide)]
  simp [Finset.sum_range_succ, h.low 0 (by decide),h.low 1 (by decide),h.low 2 (by decide),
    h.base,h.cubic,edgeD,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem dotGapFour {P Q : ℝ → Points 7} {C S T : Points 7}
    (hP : pointSmooth P) (hQ : pointSmooth Q) (h : ChartGap P Q C S T)
    (i j : Fin 7) :
    coeff (alongDot P i j) 4 = coeff (alongDot Q i j) 4 +
      2*edgeD bipyramid T i j + 4*edgeExtra C S i j := by
  unfold alongDot
  rw [coeffInner hP hP i j 4 (by decide),coeffInner hQ hQ i j 4 (by decide)]
  simp [Finset.sum_range_succ,h.low 0 (by decide),h.low 1 (by decide),h.low 2 (by decide),
    h.base,h.linear,h.cubic,h.quartic,edgeD,edgeExtra,Pi.smul_apply,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem dotGapBase {P Q : ℝ → Points 7} {C S T : Points 7}
    (h : ChartGap P Q C S T) (i j : Fin 7) : alongDot Q i j 0 = ⟪bipyramid i,bipyramid j⟫ := by
  have hQ : Q 0 = bipyramid := (jetPoint_zero Q).symm.trans h.base
  simp [alongDot,hQ]

theorem dotGapLinear {P Q : ℝ → Points 7} {C S T : Points 7}
    (hQ : pointSmooth Q) (h : ChartGap P Q C S T) (i j : Fin 7) :
    coeff (alongDot Q i j) 1 = 2*edgeD bipyramid C i j := by
  unfold alongDot
  rw [coeffInner hQ hQ i j 1 (by decide)]
  simp [Finset.sum_range_succ,h.base,h.linear,Pi.smul_apply,edgeD,real_inner_smul_left,
    real_inner_smul_right]
  ring

private theorem complement_hasDeriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
  have e : ((fun _ : ℝ => (1:ℝ))-id) = (fun t : ℝ => 1-t) := by
    funext t
    rfl
  have hd := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  rw [e] at hd
  simpa only [zero_sub] using hd

private theorem invOne_hasDeriv (x : ℝ) (h : 1-x ≠ 0) :
    HasDerivAt invOne (1/(1-x)^2) x := by
  have hv := (complement_hasDeriv x).inv h
  change HasDerivAt (fun t : ℝ => (1-t)⁻¹) (-(-1:ℝ)/(1-x)^2) x at hv
  have e : invOne = fun t : ℝ => (1-t)⁻¹ := by
    funext t
    simp only [invOne,one_div]
  rw [e]
  simpa only [neg_neg] using hv

theorem invOne_first (x : ℝ) (h : 1-x ≠ 0) :
    deriv invOne x = 1/(1-x)^2 := (invOne_hasDeriv x h).deriv

theorem invOne_second (x : ℝ) (h : 1-x ≠ 0) :
    iteratedDeriv 2 invOne x = 2/(1-x)^3 := by
  have ho : {t : ℝ | t ≠ 0} ∈ 𝓝 (1-x) :=
    isOpen_compl_singleton.mem_nhds (by simpa using h)
  have hc : ContinuousAt (fun t : ℝ => 1-t) x := by fun_prop
  have E : ∀ᶠ t in 𝓝 x, 1-t ≠ 0 := hc ho
  have he : deriv invOne =ᶠ[𝓝 x] fun t => ((1-t)^2)⁻¹ := by
    filter_upwards [E] with t ht
    simpa [one_div] using invOne_first t ht
  rw [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  have hp := ((complement_hasDeriv x).pow 2).inv (pow_ne_zero 2 h)
  have hd := hp.deriv
  change deriv (fun t : ℝ => ((1-t)^2)⁻¹) x =
    -((2:ℝ)*(1-x)^(2-1:ℕ)*(-1)) / ((1-x)^2)^2 at hd
  rw [hd]
  field_simp [h] <;> ring

end Sphere.Proofs.M613Work
