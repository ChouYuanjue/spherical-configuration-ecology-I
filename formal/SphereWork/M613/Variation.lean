import SphereWork.M613.Delta
import SphereWork.M613.Spectrum
import SphereWork.M613.Noncolliding

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Topology

def alongEnergy (P : ℝ → Points 7) (r : ℝ) : ℝ := Energy (dot invOne) (P r)

theorem baseDenNe (i j : Fin 7) (h : i<j) :
    1-⟪bipyramid i,bipyramid j⟫ ≠ 0 := by
  have hh : (qden0 i j).real = 1-⟪bipyramid i,bipyramid j⟫ := by
    simp only [qden0, Surd.real_add, Surd.real_neg, qs, Surd.real_scalar]
    rw [qdot_sound, ← weightedDot_eq, qbSound,qbSound, sub_eq_add_neg]
  rw [← hh]
  exact qdenReal_ne i j h

private theorem alongEdgeSmooth {P : ℝ → Points 7} (hP : pointSmooth P)
    (b : P 0 = bipyramid) (i j : Fin 7) (hij : i<j) :
    ContDiffAt ℝ 4 (fun r => (1-alongDot P i j r)⁻¹) 0 := by
  have h := (contDiffAt_const (c:=(1:ℝ))).sub (smoothInner hP hP i j)
  exact h.inv (by simpa [alongDot,b] using baseDenNe i j hij)

theorem alongEnergy_smooth {P : ℝ → Points 7} (hP : pointSmooth P)
    (b : P 0 = bipyramid) : ContDiffAt ℝ 4 (alongEnergy P) 0 := by
  unfold alongEnergy Energy dot invOne
  simp only [one_div]
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j hj
  exact alongEdgeSmooth hP b i j (Finset.mem_filter.mp hj).2

private theorem alongEnergy_coeffSum {P : ℝ → Points 7} (hP : pointSmooth P)
    (b : P 0 = bipyramid) (n : ℕ) (hn : n≤4) :
    coeff (alongEnergy P) n =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i<j),
        coeff (fun r => (1-alongDot P i j r)⁻¹) n := by
  unfold alongEnergy Energy dot invOne
  simp only [one_div]
  have h (i : Fin 7) : ∀ j ∈ Finset.univ.filter (fun j => i<j),
      ContDiffAt ℝ 4 (fun r => (1-alongDot P i j r)⁻¹) 0 :=
    fun j hj => alongEdgeSmooth hP b i j (Finset.mem_filter.mp hj).2
  refine (coeff_sum Finset.univ _ (fun i _ => ContDiffAt.sum (h i)) n hn).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact coeff_sum _ _ (h i) n hn

private def firstEdge (V : Points 7) (i j : Fin 7) : ℝ :=
  deriv invOne ⟪bipyramid i,bipyramid j⟫ * edgeD bipyramid V i j
private def secondEdge (V : Points 7) (i j : Fin 7) : ℝ :=
  iteratedDeriv 2 invOne ⟪bipyramid i,bipyramid j⟫ * (edgeD bipyramid V i j)^2 +
    deriv invOne ⟪bipyramid i,bipyramid j⟫ *
      (2*⟪V i,V j⟫ - ⟪bipyramid i,bipyramid j⟫*(‖V i‖^2+‖V j‖^2))

private theorem edgeSecondCross (C S : Points 7) (i j : Fin 7) :
    secondEdge (C+S) i j-secondEdge C i j-secondEdge S i j =
      2*iteratedDeriv 2 invOne ⟪bipyramid i,bipyramid j⟫ *
        edgeD bipyramid C i j * edgeD bipyramid S i j +
      2*deriv invOne ⟪bipyramid i,bipyramid j⟫ * edgeExtra C S i j := by
  unfold secondEdge edgeD edgeExtra
  simp only [Pi.add_apply, ← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right]
  rw [real_inner_comm (S i) (C i),real_inner_comm (S j) (C j)]
  ring

theorem energyGapLow {P Q : ℝ → Points 7} {C S T : Points 7}
    (hP : pointSmooth P) (hQ : pointSmooth Q) (h : ChartGap P Q C S T)
    (n : ℕ) (hn : n ≤ 2) : coeff (alongEnergy P) n = coeff (alongEnergy Q) n := by
  have hb : Q 0 = bipyramid := (jetPoint_zero Q).symm.trans h.base
  have hb' : P 0 = bipyramid := (jetPoint_zero P).symm.trans ((h.low 0 (by decide)).trans h.base)
  rw [alongEnergy_coeffSum hP hb' n (by omega),alongEnergy_coeffSum hQ hb n (by omega)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  have h0 := dotGapLow hP hQ h i j 0 (by decide)
  simp only [coeff_zero] at h0
  refine coeffResLow (f:=alongDot P i j) (g:=alongDot Q i j) (smoothInner hP hP i j) (smoothInner hQ hQ i j) h0 ?_
    (dotGapLow hP hQ h i j 1 (by decide)) (dotGapLow hP hQ h i j 2 (by decide)) n hn
  rw [dotGapBase h]
  exact baseDenNe i j (Finset.mem_filter.mp hj).2

theorem energyGapThree {P Q : ℝ → Points 7} {C S T : Points 7}
    (hP : pointSmooth P) (hQ : pointSmooth Q) (h : ChartGap P Q C S T) :
    coeff (alongEnergy P) 3 = coeff (alongEnergy Q) 3 + 2*firstVar invOne bipyramid S := by
  have hb : Q 0 = bipyramid := (jetPoint_zero Q).symm.trans h.base
  have hb' : P 0 = bipyramid := (jetPoint_zero P).symm.trans ((h.low 0 (by decide)).trans h.base)
  rw [alongEnergy_coeffSum hP hb' 3 (by decide),alongEnergy_coeffSum hQ hb 3 (by decide)]
  have he (i j : Fin 7) (hij : i<j) :
      coeff (fun r => (1-alongDot P i j r)⁻¹) 3 =
        coeff (fun r => (1-alongDot Q i j r)⁻¹) 3 + 2*firstEdge S i j := by
    have h0 := dotGapLow hP hQ h i j 0 (by decide)
    simp only [coeff_zero] at h0
    have hd : 1-alongDot Q i j 0 ≠ 0 := by rw [dotGapBase h]; exact baseDenNe i j hij
    rw [coeffResThree (f:=alongDot P i j) (g:=alongDot Q i j) (smoothInner hP hP i j) (smoothInner hQ hQ i j) h0 hd
      (dotGapLow hP hQ h i j 1 (by decide)) (dotGapLow hP hQ h i j 2 (by decide)),
      dotGapThree hP hQ h,dotGapBase h]
    rw [firstEdge,invOne_first _ (baseDenNe i j hij)]
    ring
  calc
    _ = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i<j),
        (coeff (fun r => (1-alongDot Q i j r)⁻¹) 3 + 2*firstEdge S i j) := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => he i j (Finset.mem_filter.mp hj).2
    _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum,firstVar,firstEdge]

theorem energyGapFour {P Q : ℝ → Points 7} {C S T : Points 7}
    (hP : pointSmooth P) (hQ : pointSmooth Q) (h : ChartGap P Q C S T) :
    coeff (alongEnergy P) 4 = coeff (alongEnergy Q) 4 + 2*firstVar invOne bipyramid T +
      2*(secondVar invOne bipyramid (C+S)-secondVar invOne bipyramid C-secondVar invOne bipyramid S) := by
  have hb : Q 0 = bipyramid := (jetPoint_zero Q).symm.trans h.base
  have hb' : P 0 = bipyramid := (jetPoint_zero P).symm.trans ((h.low 0 (by decide)).trans h.base)
  rw [alongEnergy_coeffSum hP hb' 4 (by decide),alongEnergy_coeffSum hQ hb 4 (by decide)]
  have he (i j : Fin 7) (hij : i<j) :
      coeff (fun r => (1-alongDot P i j r)⁻¹) 4 =
        coeff (fun r => (1-alongDot Q i j r)⁻¹) 4 + 2*firstEdge T i j +
          2*(secondEdge (C+S) i j-secondEdge C i j-secondEdge S i j) := by
    have h0 := dotGapLow hP hQ h i j 0 (by decide)
    simp only [coeff_zero] at h0
    have hd : 1-alongDot Q i j 0 ≠ 0 := by rw [dotGapBase h]; exact baseDenNe i j hij
    rw [coeffResFour (f:=alongDot P i j) (g:=alongDot Q i j) (smoothInner hP hP i j) (smoothInner hQ hQ i j) h0 hd
      (dotGapLow hP hQ h i j 1 (by decide)) (dotGapLow hP hQ h i j 2 (by decide)),
      dotGapThree hP hQ h,dotGapFour hP hQ h,dotGapBase h,dotGapLinear hQ h]
    rw [edgeSecondCross,firstEdge,invOne_first _ (baseDenNe i j hij),invOne_second _ (baseDenNe i j hij)]
    ring
  calc
    _ = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i<j),
        (coeff (fun r => (1-alongDot Q i j r)⁻¹) 4 + 2*firstEdge T i j +
          2*(secondEdge (C+S) i j-secondEdge C i j-secondEdge S i j)) := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => he i j (Finset.mem_filter.mp hj).2
    _ = _ := by simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,firstVar,secondVar,firstEdge,secondEdge]

end Sphere.Proofs.M613Work
