import SphereTasks.Part1B
import SphereTasks.Part2
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M215Aux
variable {n : ℕ} {X : Points n} {f g : ℝ → ℝ} {c : ℝ}

lemma transfer_min (hm : Minimum (dot f) X)
    (hc : Contact X f (fun t => c + g t))
    (hstrict : ∀ t ∉ InnerValues X, f t < c + g t) :
    Minimum (dot g) X := by
  refine ⟨hm.1, fun Y hy => ?_⟩
  let C := ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c
  have eq : C + Energy (dot g) X = Energy (dot f) X := by
    unfold C Energy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj =>
      (hc _ ⟨i,j,(Finset.mem_filter.mp hj).2,rfl⟩).1
  apply (add_le_add_iff_left C).mp
  rw [eq]
  refine (hm.2 Y hy).trans ?_
  unfold C Energy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : ⟪Y i,Y j⟫ ∈ InnerValues X
  · exact (hc _ h).1.symm.le
  · exact (hstrict _ h).le

/-- Every term is nondecreasing; one edge sees the nonrotational velocity. -/
lemma curvature (hc : Contact X f (fun t => c + g t))
    (v : Points n) (hv : ¬ ∀ i j, i < j → edgeD X v i j = 0) :
    secondVar f X v < secondVar g X v := by
  let q (a : ℝ → ℝ) (i j : Fin n) :=
    iteratedDeriv 2 a ⟪X i,X j⟫ * (edgeD X v i j)^2 +
      deriv a ⟪X i,X j⟫ * (2 * ⟪v i,v j⟫ - ⟪X i,X j⟫ * (‖v i‖^2 + ‖v j‖^2))
  have hd (i j : Fin n) (hij : i < j) :
      deriv g ⟪X i,X j⟫ = deriv f ⟪X i,X j⟫ ∧
      iteratedDeriv 2 f ⟪X i,X j⟫ < iteratedDeriv 2 g ⟪X i,X j⟫ := by
    simpa only [deriv_const_add, iteratedDeriv_const_add (by decide : 0 < 2)]
      using (hc _ ⟨i,j,hij,rfl⟩).2
  have hle (i j : Fin n) (hij : i < j) : q f i j ≤ q g i j := by
    unfold q
    rw [(hd i j hij).1]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hd i j hij).2.le (sq_nonneg _)) _
  push Not at hv
  obtain ⟨i,j,hij,hn⟩ := hv
  have hlt : q f i j < q g i j := by
    unfold q
    rw [(hd i j hij).1]
    exact add_lt_add_left (mul_lt_mul_of_pos_right (hd i j hij).2 (sq_pos_of_ne_zero hn)) _
  exact Finset.sum_lt_sum
    (fun a _ => Finset.sum_le_sum fun b hb => hle a b (Finset.mem_filter.mp hb).2)
    ⟨i,Finset.mem_univ i, Finset.sum_lt_sum
      (fun b hb => hle i b (Finset.mem_filter.mp hb).2)
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hij⟩,hlt⟩⟩

end M215Aux

open M215Aux

theorem verifiedM215 (hM213 : M213) (hM214 : M214) (hM126 : M126) (hM129 : M129)
    (hM128 : M128) (hM201 : M201) : M215 := by
  clear hM201
  intro n X hn hr hnodes D L hD hd hL
  have hX : Configuration X := by obtain ⟨_,_,hm⟩ := hr; exact hm.1
  have h2 : 2 ≤ n := by omega
  obtain ⟨w,a,ha,hmin⟩ := hM213 n X h2 hX hnodes
  obtain ⟨k,p,b,c,hp,_,hl,hs,hk,hc,hstrict⟩ := hM214 n X h2 hX w a ha D L hD hd hL
  refine ⟨k,p,b,hp,hl,hs,hk,transfer_min hmin hc hstrict,?_⟩
  have smooth : ContDiff ℝ 2 (mixture w a) := by
    unfold mixture expPot
    fun_prop
  have hnn := (hM126 n _ X smooth.contDiffOn hmin).2.1
  intro v hv hnr
  have he := mt (hM129 n X v hX (hM128 n hn X hr) hv).mp hnr
  exact lt_of_le_of_lt (hnn v hv) (curvature hc v he)

end Sphere.Proofs
