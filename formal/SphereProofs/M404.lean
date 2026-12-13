import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Jensen

namespace Sphere.Proofs
open Sphere.Tasks Filter Asymptotics
open scoped BigOperators Topology
noncomputable section

private theorem pospow_zero (j : ℕ) (hj : 2 ≤ j) :
    HasDerivAt (fun x : ℝ => (max 0 x)^j) 0 0 := by
  have hb : (fun x : ℝ => (max 0 x)^j) =O[𝓝 0] (fun x : ℝ => ‖x‖^j) := by
    apply IsBigO.of_bound 1
    filter_upwards with x
    have h0 : 0 ≤ max 0 x := le_max_left _ _
    have hle : max 0 x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 j), abs_of_nonneg h0] using pow_le_pow_left₀ h0 hle j
  have ho := hb.trans_isLittleO (isLittleO_norm_pow_id (by omega : 1 < j))
  apply hasDerivAt_iff_isLittleO.mpr
  simpa [show j ≠ 0 by omega] using ho

private theorem pospow_deriv (j : ℕ) (hj : 2 ≤ j) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (max 0 x)^j) ((j:ℝ)*(max 0 x)^(j-1) * (if 0 < x then 1 else 0)) x := by
  by_cases hx : 0 < x
  · have he : (fun y : ℝ => (max 0 y)^j) =ᶠ[𝓝 x] (fun y => y^j) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [max_eq_right hy.le]
    have hd := ((hasDerivAt_id x).pow j).congr_of_eventuallyEq he
    simpa [hx, max_eq_right hx.le] using hd
  · by_cases hx0 : x = 0
    · subst x
      simpa [show j-1 ≠ 0 by omega] using pospow_zero j hj
    · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hx0
      have he : (fun y : ℝ => (max 0 y)^j) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [Iio_mem_nhds hxn] with y hy
        rw [max_eq_left hy.le]
        simp [show j ≠ 0 by omega]
      have hd := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he
      simpa [hx] using hd

private theorem trunc_term_deriv (j : ℕ) (hj : 2 ≤ j) (t w : ℝ) :
    HasDerivAt (fun w : ℝ => (max 0 (t-w))^j) (-(j:ℝ)*(max 0 (t-w))^(j-1)) w := by
  have hd := (pospow_deriv j hj (t-w)).comp w ((hasDerivAt_const w t).sub (hasDerivAt_id w))
  by_cases h : 0 < t-w
  · convert hd using 1 <;> try simp [h] <;> try ring
    funext x; rfl
  · have hz : max 0 (t-w) = 0 := max_eq_left (le_of_not_gt h)
    convert hd using 1 <;> try simp [h,hz,show j-1 ≠ 0 by omega] <;> try ring
    funext x; rfl

private theorem trunc_deriv (m j : ℕ) (b t : Fin m → ℝ) (hj : 2 ≤ j) (w : ℝ) :
    HasDerivAt (truncPower b t j) (-(j:ℝ)*truncPower b t (j-1) w) w := by
  have hh := HasDerivAt.sum (u := Finset.univ) (fun i _ => (trunc_term_deriv j hj (t i) w).const_mul (b i))
  convert hh using 1
  · funext x; simp [truncPower, Finset.sum_apply]
  · simp only [truncPower, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem pospow_split (j : ℕ) (hj : 1 ≤ j) (x : ℝ) :
    (max 0 x)^j = x^j - (-1:ℝ)^j * (max 0 (-x))^j := by
  by_cases h : 0 ≤ x
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    simp [show j ≠ 0 by omega]
  · have hx : x ≤ 0 := le_of_not_ge h
    rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx)]
    have hz : (0:ℝ)^j = 0 := zero_pow (by omega)
    have hsign : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by rw [← mul_pow]; norm_num
    rw [hz, show -x = (-1:ℝ)*x by ring, mul_pow, ← mul_assoc, hsign]
    ring

private theorem trunc_split (m j : ℕ) (b t : Fin m → ℝ) (hj : 1 ≤ j) (w : ℝ) :
    truncPower b t j w = (∑ i, b i*(t i-w)^j)-(-1:ℝ)^j*truncPower b (-t) j (-w) := by
  unfold truncPower
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh := pospow_split j hj (t i-w)
  simp only [Pi.neg_apply] at *
  have heq : -t i - -w = -(t i-w) := by ring
  rw [heq, hh]
  ring

private def chordGap (L U w s : ℝ) :=
  (U-L)*max 0 (s-w) - (U-w)*max 0 (s-L) - (w-L)*max 0 (s-U)

private theorem chord_gap_nonpos (L U w s : ℝ) (hL : L ≤ w) (hU : w ≤ U) : chordGap L U w s ≤ 0 := by
  unfold chordGap
  by_cases hsL : s ≤ L
  · rw [max_eq_left (by linarith : s-w ≤ 0), max_eq_left (by linarith : s-L ≤ 0), max_eq_left (by linarith : s-U ≤ 0)]
    ring_nf
    exact le_rfl
  by_cases hsU : U ≤ s
  · rw [max_eq_right (by linarith : 0 ≤ s-w), max_eq_right (by linarith : 0 ≤ s-L), max_eq_right (by linarith : 0 ≤ s-U)]
    ring_nf
    exact le_rfl
  by_cases hsw : s ≤ w
  · rw [max_eq_left (by linarith : s-w ≤ 0), max_eq_right (by linarith : 0 ≤ s-L), max_eq_left (by linarith : s-U ≤ 0)]
    have hh := mul_nonneg (show 0 ≤ U-w by linarith) (show 0 ≤ s-L by linarith)
    nlinarith
  · rw [max_eq_right (by linarith : 0 ≤ s-w), max_eq_right (by linarith : 0 ≤ s-L), max_eq_left (by linarith : s-U ≤ 0)]
    have hh := mul_nonneg (show 0 ≤ w-L by linarith) (show 0 ≤ U-s by linarith)
    nlinarith

private theorem chord_gap_zero (L U w s : ℝ) (hL : L ≤ w) (hU : w ≤ U)
    (hs : s ≤ L ∨ U ≤ s) : chordGap L U w s = 0 := by
  unfold chordGap
  rcases hs with hs | hs
  · rw [max_eq_left (by linarith : s-w ≤ 0), max_eq_left (by linarith : s-L ≤ 0), max_eq_left (by linarith : s-U ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ s-w), max_eq_right (by linarith : 0 ≤ s-L), max_eq_right (by linarith : 0 ≤ s-U)]
    ring

private def nodeSet {m : ℕ} (t : Fin m → ℝ) : Finset ℝ := Finset.univ.image t
private def nodeWeight {m : ℕ} (b t : Fin m → ℝ) (s : ℝ) : ℝ := ∑ i ∈ Finset.univ.filter (fun i => t i = s), b i

private theorem trunc_group {m : ℕ} (b t : Fin m → ℝ) (w : ℝ) :
    truncPower b t 1 w = ∑ s ∈ nodeSet t, nodeWeight b t s * max 0 (s-w) := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := nodeSet t) (g := t)
    (fun i _ => Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    (fun i => b i * max 0 (t i-w))
  have hh : (∑ s ∈ nodeSet t, nodeWeight b t s * max 0 (s-w)) =
      ∑ s ∈ nodeSet t, ∑ i ∈ Finset.univ.filter (fun i => t i=s), b i * max 0 (t i-w) := by
    apply Finset.sum_congr rfl
    intro s _
    unfold nodeWeight
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [hh,h]
  simp [truncPower]

private theorem nonnegative_between {m : ℕ} (b t : Fin m → ℝ) (L U w : ℝ)
    (hLU : L < U) (hLw : L ≤ w) (hwU : w ≤ U)
    (hL : 0 ≤ truncPower b t 1 L) (hU : 0 ≤ truncPower b t 1 U)
    (hinner : ∀ s ∈ nodeSet t, L < s → s < U → nodeWeight b t s ≤ 0) :
    0 ≤ truncPower b t 1 w := by
  have hgap : 0 ≤ ∑ s ∈ nodeSet t, nodeWeight b t s * chordGap L U w s := by
    apply Finset.sum_nonneg
    intro s hs
    by_cases hout : s ≤ L ∨ U ≤ s
    · rw [chord_gap_zero L U w s hLw hwU hout, mul_zero]
    · have hsl : L < s := by push_neg at hout; exact hout.1
      have hsu : s < U := by push_neg at hout; exact hout.2
      exact mul_nonneg_of_nonpos_of_nonpos (hinner s hs hsl hsu) (chord_gap_nonpos L U w s hLw hwU)
  have hid (s : ℝ) : nodeWeight b t s * chordGap L U w s =
      (U-L)*(nodeWeight b t s * max 0 (s-w)) -
      (U-w)*(nodeWeight b t s * max 0 (s-L)) -
      (w-L)*(nodeWeight b t s * max 0 (s-U)) := by unfold chordGap; ring
  simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, ← trunc_group] at hgap
  have ha := mul_nonneg (show 0 ≤ U-w by linarith) hL
  have hb := mul_nonneg (show 0 ≤ w-L by linarith) hU
  nlinarith

private theorem trunc_breakpoints {m : ℕ} (b t : Fin m → ℝ) (l u : ℝ) (hlu : l ≤ u)
    (hl : 0 ≤ truncPower b t 1 l) (hu : 0 ≤ truncPower b t 1 u)
    (hcheck : ∀ i, t i ∈ Set.Ioo l u → 0 < nodeWeight b t (t i) → 0 ≤ truncPower b t 1 (t i)) :
    ∀ w ∈ Set.Icc l u, 0 ≤ truncPower b t 1 w := by
  classical
  let T : Finset ℝ := {l,u} ∪ (nodeSet t).filter (fun s => l < s ∧ s < u ∧ 0 < nodeWeight b t s)
  have hTl : l ∈ T := by simp [T]
  have hTu : u ∈ T := by simp [T]
  have hTbound (s : ℝ) (hs : s ∈ T) : l ≤ s ∧ s ≤ u := by
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hs
    rcases hs with (rfl | rfl) | ⟨_,h1,h2,_⟩
    · exact ⟨le_rfl,hlu⟩
    · exact ⟨hlu,le_rfl⟩
    · exact ⟨h1.le,h2.le⟩
  have hTgood (s : ℝ) (hs : s ∈ T) : 0 ≤ truncPower b t 1 s := by
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hs
    rcases hs with (rfl | rfl) | ⟨hs,h1,h2,hpos⟩
    · exact hl
    · exact hu
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact hcheck i ⟨h1,h2⟩ hpos
  intro w hw
  by_cases hwT : w ∈ T
  · exact hTgood w hwT
  let left := T.filter (fun s => s ≤ w)
  let right := T.filter (fun s => w ≤ s)
  have hlne : left.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨hTl, hw.1⟩⟩
  have hrne : right.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hTu, hw.2⟩⟩
  let L := left.max' hlne
  let U := right.min' hrne
  have hLm : L ∈ left := Finset.max'_mem left hlne
  have hUm : U ∈ right := Finset.min'_mem right hrne
  have hLT : L ∈ T := (Finset.mem_filter.mp hLm).1
  have hUT : U ∈ T := (Finset.mem_filter.mp hUm).1
  have hLw : L ≤ w := (Finset.mem_filter.mp hLm).2
  have hwU : w ≤ U := (Finset.mem_filter.mp hUm).2
  have hLw' : L < w := lt_of_le_of_ne hLw (by intro h; exact hwT (h ▸ hLT))
  have hwU' : w < U := lt_of_le_of_ne hwU (by intro h; exact hwT (h.symm ▸ hUT))
  have hinside : ∀ s ∈ nodeSet t, L < s → s < U → nodeWeight b t s ≤ 0 := by
    intro s hs hsL hsU
    by_contra hh
    have hp : 0 < nodeWeight b t s := lt_of_not_ge hh
    have hls : l < s := lt_of_le_of_lt (hTbound L hLT).1 hsL
    have hsu : s < u := lt_of_lt_of_le hsU (hTbound U hUT).2
    have hsT : s ∈ T := by
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hs,hls,hsu,hp⟩
    by_cases hsw : s ≤ w
    · have hmem : s ∈ left := Finset.mem_filter.mpr ⟨hsT,hsw⟩
      have hh' : s ≤ L := Finset.le_max' left s hmem
      linarith
    · have hmem : s ∈ right := Finset.mem_filter.mpr ⟨hsT, le_of_not_ge hsw⟩
      have hh' : U ≤ s := Finset.min'_le right s hmem
      linarith
  exact nonnegative_between b t L U w (lt_trans hLw' hwU') hLw hwU (hTgood L hLT) (hTgood U hUT) hinside

set_option maxHeartbeats 2000000 in
theorem verifiedM404 : M404 := by
  intro m b t
  refine ⟨fun j hj w => trunc_deriv m j b t hj w,
    fun j hj w => trunc_split m j b t hj w, ?_⟩
  intro l u hlu hl hu hcheck
  apply trunc_breakpoints b t l u hlu hl hu
  intro i hi hpos
  exact hcheck i hi hpos
end
end Sphere.Proofs
