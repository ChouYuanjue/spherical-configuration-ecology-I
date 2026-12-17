import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Sphere.Proofs
open Sphere.Tasks
open Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace M411Proof

variable {n m : ℕ} {X : Points n}

/-- A modest bound suffices for the angular estimates below. -/
private lemma pi_bounds : 2 ≤ Real.pi ∧ Real.pi ≤ 3.28 := by
  have hp := Real.pi_pos
  have h4 := Real.pi_le_four
  have h := Real.cos_bound (x := Real.pi/4) (by rw [abs_of_pos (by positivity)]; linarith)
  rw [Real.cos_pi_div_four, abs_of_pos (by positivity : 0 < Real.pi/4)] at h
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hu := Real.sqrt_nonneg (2:ℝ)
  have lo : 1.414 < Real.sqrt 2 := by nlinarith
  have hi : Real.sqrt 2 < 1.5 := by nlinarith
  have b := Real.one_sub_sq_div_two_le_cos (x := Real.pi/4)
  rw [Real.cos_pi_div_four] at b
  have ub : (Real.pi/4)^4 ≤ (Real.pi/4)^2 := by
    have sq : (Real.pi/4)^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left sq (sq_nonneg (Real.pi/4))]
  exact ⟨by nlinarith, by nlinarith [(abs_le.mp h).2]⟩

private lemma ip (x y : E) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma project (hx : Configuration X) (e : E) (he : ‖e‖ = 1) :
    ∃ θ : Fin n → ℝ, (∀ i, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi) ∧
      ∀ i j (r : ℝ), r < 1 → ⟪X i,e⟫^2 + ⟪X j,e⟫^2 ≤ r →
        Real.cos (θ j - θ i) - 3*r/2 ≤ ⟪X i, X j⟫ := by
  let p := xyz 0 0 1
  have ep : ‖e‖ = ‖p‖ := by
    rw [he]
    have h : ‖p‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ip]
      change (0:ℝ)*0+0*0+1*1 = 1
      norm_num
    nlinarith [norm_nonneg p]
  let Q : O := (Submodule.span ℝ ({e-p} : Set E))ᗮ.reflection
  have qp : Q e = p := Submodule.reflection_sub ep
  let Z := fun i => Q (X i)
  let u := fun i => (⟨Z i 0,Z i 1⟩ : ℂ)
  let z := fun i => ⟪X i,e⟫
  have hz (i) : Z i 2 = z i := by
    unfold z Z
    rw [← Q.inner_map_map (X i) e, qp, ip]
    change Q (X i) 2 = Q (X i) 0 * 0 + Q (X i) 1 * 0 + Q (X i) 2 * 1
    ring
  have rad (i) : ‖u i‖^2 = 1 - z i^2 := by
    have h : ⟪Z i,Z i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, Q.norm_map, hx.2 i, one_pow]
    rw [ip, hz i] at h
    rw [Complex.sq_norm,Complex.normSq_apply]
    change Z i 0*Z i 0 + Z i 1*Z i 1 = _
    linarith
  refine ⟨fun i => (u i).arg, fun i => ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  intro i j r hr h
  change z i^2 + z j^2 ≤ r at h
  have pi : 0 < ‖u i‖ := by nlinarith [rad i, norm_nonneg (u i), sq_nonneg (z j)]
  have pj : 0 < ‖u j‖ := by nlinarith [rad j, norm_nonneg (u j), sq_nonneg (z i)]
  have ub : ‖u i‖*‖u j‖ ≤ 1 := by
    nlinarith [rad i,rad j,sq_nonneg (z i),
      sq_nonneg (z j),sq_nonneg (‖u i‖-‖u j‖)]
  have lb : 1-r ≤ ‖u i‖*‖u j‖ := by
    have eq : (‖u i‖*‖u j‖)^2 = (1-z i^2)*(1-z j^2) := by rw [mul_pow,rad i,rad j]
    have nn : 0 ≤ r := by nlinarith [sq_nonneg (z i),sq_nonneg (z j)]
    nlinarith [sq_nonneg (z i*z j),mul_pos pi pj]
  have ortho (k) (pk : 0 < ‖u k‖) :
      Z k 0 = ‖u k‖ * Real.cos (u k).arg ∧ Z k 1 = ‖u k‖ * Real.sin (u k).arg := by
    rw [Complex.cos_arg (norm_pos_iff.mp pk), Complex.sin_arg, mul_div_cancel₀ _ pk.ne',
      mul_div_cancel₀ _ pk.ne']
    exact ⟨rfl,rfl⟩
  have dot : ⟪X i,X j⟫ = ‖u i‖*‖u j‖*Real.cos ((u j).arg - (u i).arg) + z i*z j := by
    rw [← Q.inner_map_map]
    change ⟪Z i,Z j⟫ = _
    rw [ip, hz i, hz j, (ortho i pi).1, (ortho j pj).1, (ortho i pi).2, (ortho j pj).2,
      Real.cos_sub]
    ring
  rw [dot]
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one ((u j).arg-(u i).arg)) (sub_nonneg.mpr ub),
    sq_nonneg (z i+z j)]

private lemma next_ne (hm : 2 ≤ m) (i : Fin (m+1)) : i ≠ i+1 ∧ i ≠ i+1+1 := by
  have h : (i+1).val = if i = Fin.last m then 0 else i.val+1 := Fin.val_add_one i
  have k := Fin.val_add_one (i+1)
  have l : (Fin.last m).val = m := rfl
  split at h <;> split at k <;> constructor <;> omega

private lemma cycle_bound (hm : 2 ≤ m) (a : Fin (m+1) → Fin n)
    (inj : Function.Injective a) (q : ℝ) (avg : meanBelow X (m+1) q) :
    (∑ i, ⟪X (a i), X (a (i+1))⟫) < ((m+1:ℕ):ℝ)*q := by
  let ord := fun i => if a i < a (i+1) then (a i,a (i+1)) else (a (i+1),a i)
  have ord_inj : Function.Injective ord := by
    intro i j e
    unfold ord at e
    split_ifs at e with _ _ _
    · exact inj (congrArg Prod.fst e)
    · have x : i = j+1 := inj (congrArg Prod.fst e)
      have y : i+1 = j := inj (congrArg Prod.snd e)
      exact ((next_ne hm i).2 (x.trans (congrArg (·+1) y.symm))).elim
    · have x : i = j+1 := inj (congrArg Prod.snd e)
      have y : i+1 = j := inj (congrArg Prod.fst e)
      exact ((next_ne hm i).2 (x.trans (congrArg (·+1) y.symm))).elim
    · exact inj (congrArg Prod.snd e)
  have prop (i) : (ord i).1 < (ord i).2 := by
    unfold ord
    split
    · assumption
    · exact lt_of_le_of_ne (le_of_not_gt ‹_›) (inj.ne (next_ne hm i).1.symm)
  have h := avg (Finset.univ.image ord) (by rw [Finset.card_image_of_injective _ ord_inj,
    Finset.card_univ,Fintype.card_fin]) (by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact prop _)
  rw [Finset.sum_image ord_inj.injOn] at h
  refine lt_of_eq_of_lt (Finset.sum_congr rfl ?_) h
  intro i _
  unfold dGram ord
  split
  · rfl
  · exact real_inner_comm _ _

/-- On projecting to a circle, compare the entire cyclic chain, not just
    its shortest gap. The hypotheses concern only the chosen vertices. -/
private lemma obstruct (hx : Configuration X) (e : E) (he : ‖e‖ = 1)
    (hm : 2 ≤ m) (a : Fin (m+1) → Fin n) (inj : Function.Injective a)
    (r α β b q : ℝ) (hr : r < 1)
    (small : ∀ i j, i ≠ j → ⟪X (a i),e⟫^2 + ⟪X (a j),e⟫^2 ≤ r)
    (single : MaxLt X b) (avg : meanBelow X (m+1) q)
    (ha : α ≤ Real.pi) (hcos : β ≤ Real.cos α) (hb : b ≤ β-3*r/2)
    (target : ((m+1:ℕ):ℝ)*q ≤ ((m+1:ℕ):ℝ)*(β+α-3*r/2)-2*Real.pi) : False := by
  obtain ⟨θ,range,lower⟩ := project hx e he
  let σ := Tuple.sort (θ ∘ a)
  let A := a ∘ σ
  let u := θ ∘ A
  let gap (i : Fin (m+1)) :=
    (u (i+1)-u i) + (if i = Fin.last m then 2*Real.pi else 0)
  have hn (i) : 0 ≤ gap i := by
    unfold gap
    split
    · linarith [(range (A i)).2, (range (A (i+1))).1,
        show u i = θ (A i) by rfl, show u (i+1) = θ (A (i+1)) by rfl]
    · rw [add_zero, sub_nonneg]
      apply Tuple.monotone_sort (θ ∘ a)
      exact Fin.le_iff_val_le_val.mpr (by rw [Fin.val_add_one,ite_eq_right ‹_›]; omega)
  have total : (∑ i, gap i) = 2*Real.pi := by
    unfold gap
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      show (∑ i, u (i+1)) = ∑ i, u i from Equiv.sum_comp (Equiv.addRight 1) u,
      sub_self, zero_add, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have link (i) : β+α-3*r/2 - gap i ≤ ⟪X (A i), X (A (i+1))⟫ := by
    have ne := σ.injective.ne (next_ne hm i).1
    have h := lower (A i) (A (i+1)) r hr (small _ _ ne)
    have cg : Real.cos (gap i) = Real.cos (θ (A (i+1)) - θ (A i)) := by
      unfold gap
      split
      · exact Real.cos_add_two_pi _
      · rw [add_zero]; rfl
    have hcap : ⟪X (A i),X (A (i+1))⟫ < b := by
      rcases lt_or_gt_of_ne (inj.ne ne) with g | g
      · exact single _ _ g
      · rw [real_inner_comm]
        exact single _ _ g
    have hgap : α ≤ gap i := by
      by_contra! bad
      have ca := Real.cos_lt_cos_of_nonneg_of_le_pi (hn i) ha bad
      linarith
    have lip := Real.abs_cos_sub_cos_le (gap i) α
    rw [abs_of_nonneg (sub_nonneg.mpr hgap)] at lip
    linarith [(abs_le.mp lip).1]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => link i)
  rw [Finset.sum_sub_distrib, total, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at sum
  exact (cycle_bound hm A (inj.comp σ.injective) q avg).not_ge (target.trans sum)

private lemma pick_one {b : ℝ} (h : meanBelow X 1 b) : MaxLt X b := by
  intro i j ij
  have p := h {(i,j)} (by simp) (by simp [ij])
  simpa [dGram] using p

private lemma pair_bound (e : E) (r : ℝ) (h : (∑ i, ⟪X i,e⟫^2) ≤ r)
    (i j : Fin n) (ij : i ≠ j) : ⟪X i,e⟫^2 + ⟪X j,e⟫^2 ≤ r := by
  rw [← Finset.sum_pair (f := fun i => ⟪X i,e⟫^2) ij]
  exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) h

private lemma estimates (hx : Configuration X) (hn : n = 7 ∨ n = 8) (pr : profileOK X) :
    MaxLt X (if n = 7 then 0.635 else 0.605) ∧
    ∀ e : E, ‖e‖ = 1 →
      (if n = 7 then (1 : ℝ)/50 else 1/15) < ∑ i, ⟪X i,e⟫^2 ∧
      (n = 8 → {i | ⟪X i,e⟫ = 0}.ncard ≤ 5) := by
  obtain ⟨p,pu⟩ := pi_bounds
  rcases hn with rfl | rfl
  · have bound : MaxLt X 0.635 := pick_one (pr.1 0)
    refine ⟨bound,fun e he => ⟨?_, by intro h; cases h⟩⟩
    by_contra! h
    change (∑ i, ⟪X i,e⟫^2) ≤ (1:ℝ)/50 at h
    exact obstruct hx e he (m := 6) (by decide) id Function.injective_id
      (1/50) 0.8 0.68 0.635 0.340 (by norm_num) (pair_bound e _ h)
      bound (pr.1 6) (by linarith)
      (by linarith [Real.one_sub_sq_div_two_le_cos (x := 0.8)]) (by norm_num)
      (by norm_num; linarith)
  · have bound : MaxLt X 0.605 := pick_one (pr.1 0)
    refine ⟨bound, fun e he => ⟨?_,fun _ => ?_⟩⟩
    · by_contra! h
      change (∑ i, ⟪X i,e⟫^2) ≤ (1:ℝ)/15 at h
      exact obstruct hx e he (m := 7) (by decide) id Function.injective_id
        (1/15) (Real.pi/4) 0.706 0.605 0.360 (by norm_num) (pair_bound e _ h)
        bound (pr.1 7) (by linarith)
        (by rw [Real.cos_pi_div_four]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
          Real.sqrt_nonneg (2:ℝ)]) (by norm_num) (by norm_num; linarith)
    · let S := {i | ⟪X i,e⟫ = 0}
      have sf := Set.toFinite S
      change S.ncard ≤ 5
      rw [Set.ncard_eq_toFinset_card S sf]
      by_contra! many
      have ltd : 6 ≤ sf.toFinset.card := many
      let a := (sf.toFinset.orderEmbOfFin rfl) ∘ (Fin.castLE ltd)
      have inj : Function.Injective a :=
        (sf.toFinset.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective _)
      have zero (i : Fin 6) : ⟪X (a i),e⟫ = 0 :=
        sf.mem_toFinset.mp (sf.toFinset.orderEmbOfFin_mem rfl (Fin.castLE ltd i))
      exact obstruct hx e he (m := 5) (by decide) a inj
        0 0.86 0.6302 0.605 0.395 (by norm_num) (fun i j _ => by simp [zero])
        bound (pr.1 5) (by linarith)
        (by linarith [Real.one_sub_sq_div_two_le_cos (x := 0.86)]) (by norm_num)
        (by norm_num; linarith)

private lemma critical (h201 : M201) (h202 : M202) (h126 : M126) (hr : Realizable X) :
    ∃ f, Stationary f X ∧ ∀ x < 1, 0 < deriv f x := by
  obtain ⟨V,hv,hx,mm⟩ := hr
  let f := fun t : ℝ => V (2-2*t)
  have spectrum : Spectrum f := ⟨V, hv, 0, fun _ _ => (add_zero _).symm⟩
  obtain ⟨μ, c, hp, eq⟩ := (h201 _).mp spectrum
  have h (i : ℕ) (x : ℝ) (hx : x < 1) :=
    (h202 μ hp i x hx).1
  have d : DifferentiableOn ℝ (Laplace μ) (Set.Iio 1) := by
    intro x ht
    simpa only [iteratedDeriv_zero] using (h 0 x ht).differentiableWithinAt
      (s := Set.Iio 1)
  have d' : DifferentiableOn ℝ (deriv (Laplace μ)) (Set.Iio 1) := by
    intro x ht
    simpa only [iteratedDeriv_one] using (h 1 x ht).differentiableWithinAt
      (s := Set.Iio 1)
  have d'' : DifferentiableOn ℝ (deriv (deriv (Laplace μ))) (Set.Iio 1) := by
    intro x ht
    have a := h 2 x ht
    rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at a
    exact a.differentiableWithinAt
  have cd : ContDiffOn ℝ 2 (Laplace μ) (Set.Iio 1) := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨d, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0+1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    exact ⟨d', by simp, contDiffOn_zero.mpr d''.continuousOn⟩
  have cf : ContDiffOn ℝ 2 f (Set.Iio 1) :=
    (contDiffOn_const (c := c) |>.add cd).congr (fun t ht => eq _ ht)
  have energy (Y : Points n) (hy : Configuration Y) :
      Energy (dot f) Y = Energy (chord V) Y := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold dot f chord
    rw [norm_sub_sq_real, hy.2 i, hy.2 j]
    congr 1
    ring
  have minimum : Minimum (dot f) X := by
    refine ⟨hx,fun Y hy => ?_⟩
    rw [energy _ hx, energy _ hy]
    exact mm Y hy
  refine ⟨f, (h126 n f X cf minimum).1, ?_⟩
  intro x hlt
  have localEq : f =ᶠ[𝓝 x] fun t => c + Laplace μ t :=
    eventually_of_mem (Iio_mem_nhds hlt) (fun t ht => eq t ht)
  rw [localEq.deriv_eq, deriv_const_add, ← iteratedDeriv_one]
  exact (h202 μ hp 1 x hlt).2.2

private lemma hemisphere {f : ℝ → ℝ} (hn : 2 ≤ n) (hx : Configuration X)
    (stat : Stationary f X) (hp : ∀ x < 1, 0 < deriv f x) (e : E)
    (sum : 0 < ∑ i, ⟪X i,e⟫^2) : ∃ i, ⟪X i,e⟫ < 0 := by
  by_contra! ge
  let z := fun i => ⟪X i,e⟫
  let v : Points n := fun i => z i • X i - e
  have tan : Tangent X v := by
    intro i
    simp [v,z,inner_sub_right,real_inner_smul_right,hx.2 i]
  have lt (i j) (ij : i < j) : ⟪X i,X j⟫ < 1 := by
    have p := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.1.ne ij.ne)))
    rw [norm_sub_sq_real, hx.2 i, hx.2 j] at p
    linarith
  have frame (i j) : edgeD X v i j = -(z i+z j)*(1-⟪X i,X j⟫) := by
    unfold edgeD v z
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (X j) e]
    ring
  have nn (i j) (ij : i < j) : deriv f ⟪X i,X j⟫ * edgeD X v i j ≤ 0 := by
    rw [frame]
    exact mul_nonpos_of_nonneg_of_nonpos (hp _ (lt i j ij)).le
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg (ge i) (ge j)))
        (sub_nonneg.mpr (lt i j ij).le))
  have eq := stat v tan
  unfold firstVar at eq
  have eq' (i j) (ij : i < j) : z i + z j = 0 := by
    have row := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ =>
      Finset.sum_nonpos fun l hl => nn k l (Finset.mem_filter.mp hl).2)).mp eq i (Finset.mem_univ _)
    have h := (Finset.sum_eq_zero_iff_of_nonpos (fun l hl =>
      nn i l (Finset.mem_filter.mp hl).2)).mp row j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij⟩)
    rw [frame] at h
    exact neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (hp _ (lt i j ij)).ne')).resolve_right (sub_pos.mpr (lt i j ij)).ne')
  have zero (i) : z i = 0 := by
    let j : Fin n := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
    have ne : i ≠ j := by
      intro e
      have h := congrArg Fin.val e
      change i.val = if i.val = 0 then 1 else 0 at h
      split at h <;> omega
    have a : 0 ≤ z i := ge i
    have b : 0 ≤ z j := ge j
    rcases lt_or_gt_of_ne ne with h | h
    · linarith [eq' i j h]
    · linarith [eq' j i h]
  exact (ne_of_gt sum) (Finset.sum_eq_zero fun i _ => by rw [show ⟪X i,e⟫ = 0 from zero i]; norm_num)

private lemma span_hull (hn : 2 ≤ n) (hx : Configuration X)
    (neg : ∀ e : E, ‖e‖ = 1 → ∃ i, ⟪X i,e⟫ < 0) :
    FullRank X ∧ (0:E) ∈ interior (convexHull ℝ (Set.range X)) := by
  have normed (v : E) (h : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  constructor
  · unfold FullRank
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    by_contra nz
    obtain ⟨i,h⟩ := neg _ (normed v nz)
    have eq := (Submodule.mem_orthogonal _ _).mp hv (X i) (Submodule.subset_span (Set.mem_range_self i))
    rw [real_inner_smul_right, eq, mul_zero] at h
    exact h.false
  let s := Metric.sphere (0:E) 1
  let F := fun e : E => ∑ i, min 0 ⟪X i,e⟫
  let i₀ : Fin n := ⟨0,by omega⟩
  have mem : X i₀ ∈ s := by
    rw [show s = Metric.sphere (0:E) 1 by rfl, Metric.mem_sphere, dist_zero_right, hx.2]
  have cont : Continuous F := by unfold F; fun_prop
  obtain ⟨v,hv,maximum⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn ⟨X i₀,mem⟩ cont.continuousOn
  have val : F v < 0 := by
    have norm : ‖v‖ = 1 := by simpa [s, Metric.mem_sphere] using hv
    obtain ⟨i,h⟩ := neg v norm
    exact Finset.sum_neg' (fun _ _ => min_le_left _ _)
      ⟨i,Finset.mem_univ _,min_lt_of_right_lt h⟩
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨-F v/n,div_pos (neg_pos.mpr val) np,?_⟩
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  by_contra bad
  obtain ⟨f,u,hu,sep⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range X).isCompact_convexHull ℝ).isClosed bad
  obtain ⟨w,rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
  have gt (i) : ⟪y,w⟫ < ⟪X i,w⟫ := by
    rw [real_inner_comm w y, real_inner_comm w (X i)]
    exact hu.trans (sep _ (subset_convexHull ℝ _ (Set.mem_range_self i)))
  have nz : w ≠ 0 := by
    intro eq
    simpa [eq] using gt i₀
  let e := ‖w‖⁻¹ • w
  have ee := normed w nz
  have em : e ∈ s := by
    unfold s
    rw [Metric.mem_sphere,dist_zero_right]
    exact ee
  have hbound (i) : -‖y‖ ≤ min 0 ⟪X i,e⟫ := by
    refine le_min (neg_nonpos.mpr (norm_nonneg _)) ?_
    have lb : -‖y‖ ≤ ⟪y,e⟫ := by
      have h := (abs_le.mp (abs_real_inner_le_norm y e)).1
      rw [show ‖e‖ = 1 from ee,mul_one] at h
      exact h
    refine lb.trans ?_
    unfold e
    rw [real_inner_smul_right,real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (gt i).le (by positivity)
  have total := le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => hbound i) (maximum em)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at total
  linarith [(lt_div_iff₀ np).mp hy]

end M411Proof

theorem verifiedM411 (hM410 : M410) (hM126 : M126) (hM202 : M202) (hM201 : M201) : M411 := by
  intro n hn X hr
  have hx := hr.choose_spec.2.1
  have h2 : 2 ≤ n := by omega
  obtain ⟨b, est⟩ := M411Proof.estimates hx hn ((hM410 n hn X).1 hr)
  obtain ⟨f,stat,hp⟩ := M411Proof.critical hM201 hM202 hM126 hr
  have neg (e : E) (he : ‖e‖ = 1) : ∃ i, ⟪X i,e⟫ < 0 := by
    refine M411Proof.hemisphere h2 hx stat hp e (lt_trans ?_ (est e he).1)
    split <;> norm_num
  obtain ⟨rank,inside⟩ := M411Proof.span_hull h2 hx neg
  exact ⟨rank,inside,b,est⟩

end Sphere.Proofs
