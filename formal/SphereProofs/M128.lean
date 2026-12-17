import SphereTasks.Part1B
import SphereTasks.Part2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
open MeasureTheory
namespace M128Work

variable {n : ℕ}

private lemma edge_lt {X : Points n} (hx : Configuration X) {i j : Fin n} (h : i ≠ j) :
    ⟪X i,X j⟫ < 1 := by
  have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr (hx.1.ne h))
  rw [norm_sub_sq_real,hx.2 i,hx.2 j] at hp
  linarith

/-- A constant off-diagonal Gram matrix makes the augmented vectors
    (Xᵢ,1) linearly independent, so there are at most four of them. -/
private lemma simplex {X : Points n} (hx : Configuration X) {m : ℝ} (hm : m < 1)
    (he : ∀ i j, i ≠ j → ⟪X i,X j⟫ = m) : n ≤ 4 := by
  have li : LinearIndependent ℝ (fun i => (X i,(1 : ℝ))) := by
    rw [Fintype.linearIndependent_iff]
    intro u hu i
    have hv : ∑ j, u j • X j = 0 := by
      simpa only [Prod.fst_sum,Prod.smul_fst,Prod.fst_zero] using congrArg Prod.fst hu
    have hs : ∑ j, u j = 0 := by
      simpa only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,mul_one,Prod.snd_zero]
        using congrArg Prod.snd hu
    have hi := congrArg (fun x : E => ⟪X i,x⟫) hv
    simp only [inner_sum,inner_smul_right,inner_zero_right] at hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        real_inner_self_eq_norm_sq,hx.2 i,one_pow,mul_one] at hi
    have off : ∑ j ∈ Finset.univ.erase i, u j * ⟪X i,X j⟫ = -u i * m := by
      rw [show -u i = ∑ j ∈ Finset.univ.erase i, u j by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),hs,zero_sub]]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [he i j (Finset.mem_erase.mp hj).1.symm]
    rw [off] at hi
    apply (mul_eq_zero.mp (show (1-m) * u i = 0 by linarith only [hi])).resolve_left
    exact (sub_pos.mpr hm).ne'
  simpa [Module.finrank_prod] using li.fintype_card_le_finrank

/-- Sum the quadratic tests on eᵢ - eⱼ.  This is the regular simplex
    comparison without having to realize the comparison in dimension three. -/
private lemma trace_bound {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosSemidef) :
    (∑ i, ∑ j, A i j) ≤ (n : ℝ) * ∑ i, A i i := by
  have pair (i j : Fin n) : A i j + A j i ≤ A i i + A j j := by
    have h := ha.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
    have realStar (v : Fin n → ℝ) : star v = v := by ext; simp
    rw [realStar] at h
    rw [Matrix.mulVec_sub,Matrix.mulVec_single_one,Matrix.mulVec_single_one,
      sub_dotProduct,single_dotProduct,single_dotProduct] at h
    simp only [Pi.sub_apply,Matrix.col_apply,one_mul] at h
    linarith
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pair i j
  have rev : (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,rev,←Finset.mul_sum] at s
  linarith

private lemma weighted {f : ℝ → ℝ} {X : Points n} (ha : (vStress f X).PosSemidef) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, deriv f ⟪X i,X j⟫ * (1+((n:ℝ)-1)*⟪X i,X j⟫) ≤ 0 := by
  let A := vStress f X
  have row (i : Fin n) :
      ∑ j ∈ Finset.univ.erase i, deriv f ⟪X i,X j⟫ * (1+((n:ℝ)-1)*⟪X i,X j⟫) =
        (∑ j, A i j) - n * A i i := by
    rw [← Finset.add_sum_erase _ (fun j => A i j) (Finset.mem_univ i)]
    have diag : A i i = -∑ j ∈ Finset.univ.erase i, deriv f ⟪X i,X j⟫ * ⟪X i,X j⟫ :=
      by simp [A,vStress]
    have off : ∑ j ∈ Finset.univ.erase i, A i j =
        ∑ j ∈ Finset.univ.erase i, deriv f ⟪X i,X j⟫ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [A,vStress,(Finset.mem_erase.mp hj).1.symm]
    rw [diag,off]
    have eq (t : ℝ) : deriv f t * (1+((n:ℝ)-1)*t) = deriv f t + ((n:ℝ)-1)*(deriv f t*t) :=
      by ring
    simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  simp_rw [row]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  exact sub_nonpos.mpr (trace_bound ha)

private lemma plain {X : Points n} (hx : Configuration X) (hn : 1 ≤ n) :
    0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, (1+((n:ℝ)-1)*⟪X i,X j⟫) := by
  have row (i : Fin n) :
      ∑ j ∈ Finset.univ.erase i, (1+((n:ℝ)-1)*⟪X i,X j⟫) =
        ((n:ℝ)-1) * ⟪X i,∑ j, X j⟫ := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one,
      ←Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      real_inner_self_eq_norm_sq,hx.2 i,inner_sum]
    ring
  simp_rw [row]
  rw [←Finset.mul_sum,←sum_inner,real_inner_self_eq_norm_sq]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (sq_nonneg _)

/-- Subtract the force evaluated at the simplex inner product.  Every
    resulting summand is nonnegative, and strict unless the edge is tight. -/
private lemma rigidity {X : Points n} (hx : Configuration X) (hn : 1 < n)
    {f : ℝ → ℝ} (ha : (vStress f X).PosSemidef)
    (hp : ∀ x : ℝ, x < 1 → 0 < deriv f x)
    (hi : StrictMonoOn (deriv f) (Set.Iio 1)) : n ≤ 4 := by
  let r : ℝ := n-1
  have hr : 0 < r := sub_pos.mpr (by exact_mod_cast hn)
  let m := -(1/r)
  have hm : m < 1 := by
    have h := one_div_pos.mpr hr
    unfold m
    linarith
  have em : r*m = -1 := by unfold m; field_simp
  let gap (t : ℝ) := (deriv f t - deriv f m)*(1+r*t)
  have strict (x : ℝ) (hx' : x < 1) (hne : x ≠ m) : 0 < gap x := by
    rcases hne.lt_or_gt with h | h
    · apply mul_pos_of_neg_of_neg (sub_neg.mpr (hi hx' hm h))
      linarith only [em,mul_lt_mul_of_pos_left h hr]
    · apply mul_pos (sub_pos.mpr (hi hm hx' h))
      linarith only [em,mul_lt_mul_of_pos_left h hr]
  have nonneg (i j : Fin n) (h : j ∈ Finset.univ.erase i) : 0 ≤ gap ⟪X i,X j⟫ := by
    by_cases he : ⟪X i,X j⟫ = m
    · simp [gap,he]
    exact (strict _ (edge_lt hx (Finset.mem_erase.mp h).1.symm) he).le
  have totals (i : Fin n) : 0 ≤ ∑ j ∈ Finset.univ.erase i, gap ⟪X i,X j⟫ :=
    Finset.sum_nonneg (nonneg i)
  have eq : ∑ i, ∑ j ∈ Finset.univ.erase i, gap ⟪X i,X j⟫ = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => totals i)
    have h := sub_nonpos.mpr ((weighted ha).trans (mul_nonneg (hp m hm).le (plain hx hn.le)))
    simp only [gap,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    exact h
  refine simplex hx hm fun i j hij => ?_
  have row := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => totals i)).mp eq i (Finset.mem_univ i)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (nonneg i)).mp row j
    (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
  by_contra h
  exact (strict _ (edge_lt hx hij) h).ne' hz

private lemma laplace_data (hM202 : M202) {μ : Measure ℝ} (hμ : PosMeasure μ) :
    ContDiffOn ℝ 2 (Laplace μ) (Set.Iio 1) ∧
    (∀ x : ℝ, x < 1 → 0 < deriv (Laplace μ) x) ∧
    StrictMonoOn (deriv (Laplace μ)) (Set.Iio 1) := by
  have d1 (x : ℝ) (hx : x < 1) : DifferentiableAt ℝ (deriv (Laplace μ)) x := by
    simpa [iteratedDeriv_one] using (hM202 μ hμ 1 x hx).1
  refine ⟨?_,?_,?_⟩
  · refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Iio).mpr
      ⟨fun x hx => (hM202 μ hμ 0 x hx).1.differentiableWithinAt, by simp, ?_⟩
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Iio).mpr
      ⟨fun x hx => (d1 x hx).differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
    intro x hx
    simpa [iteratedDeriv_succ] using
      (hM202 μ hμ 2 x hx).1.continuousAt.continuousWithinAt (s := Set.Iio 1)
  · intro x hx
    simpa [iteratedDeriv_one] using (hM202 μ hμ 1 x hx).2.2
  · refine strictMonoOn_of_deriv_pos (convex_Iio _)
      (fun x hx => (d1 x hx).continuousAt.continuousWithinAt) ?_
    rw [interior_Iio]
    intro x hx
    simpa [iteratedDeriv_succ] using (hM202 μ hμ 2 x hx).2.2

end M128Work

open M128Work

theorem verifiedM128 (hM127 : M127) (hM201 : M201) (hM202 : M202) : M128 := by
  intro n hn X hr
  by_contra bad
  obtain ⟨V,hV,hmin⟩ := hr
  let f := fun t : ℝ => V (2-2*t)
  have hs : Spectrum f := ⟨V,hV,0,fun _ _ => (add_zero _).symm⟩
  obtain ⟨μ,c,hμ,hf⟩ := (hM201 f).mp hs
  let C := ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c
  have changeEnergy (Z : Points n) (hz : Configuration Z) :
      Energy (chord V) Z = C + Energy (dot (Laplace μ)) Z := by
    unfold C Energy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have e := hf _ (edge_lt hz (Finset.mem_filter.mp hj).2.ne)
    unfold chord
    rw [norm_sub_sq_real,hz.2 i,hz.2 j,
      show (1 : ℝ)^2-2*⟪Z i,Z j⟫+1^2 = 2-2*⟪Z i,Z j⟫ by ring]
    exact e
  have hm : Minimum (dot (Laplace μ)) X := by
    refine ⟨hmin.1,fun Y hy => ?_⟩
    have h := hmin.2 Y hy
    rw [changeEnergy X hmin.1,changeEnergy Y hy,add_le_add_iff_left] at h
    exact h
  obtain ⟨hd,hp,hi⟩ := laplace_data hM202 hμ
  have ha := (hM127 n (Laplace μ) X hd hm bad).1
  have size := rigidity hm.1 (by omega) ha hp hi
  omega

end Sphere.Proofs
