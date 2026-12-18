import SphereWork.M613.Ray
import SphereWork.M613.Arithmetic

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Topology

def rayDot (p A : ℝ) (i j : Fin 7) (r : ℝ) : ℝ :=
  ⟪ray p A r i,ray p A r j⟫

theorem rayDot_smooth (p A : ℝ) (i j : Fin 7) :
    ContDiffAt ℝ 4 (rayDot p A i j) 0 := by
  unfold rayDot; simp_rw [dotCoordinates]
  exact (((raySmooth p A i 0).mul (raySmooth p A j 0)).add
    ((raySmooth p A i 1).mul (raySmooth p A j 1))).add
      ((raySmooth p A i 2).mul (raySmooth p A j 2))

theorem rayDot_coeff (p A : ℝ) (i j : Fin 7) (n : ℕ) (hn : n ≤ 4) :
    coeff (rayDot p A i j) n = (qedge p A i j n).real := by
  let x := fun (k : Fin 3) (r : ℝ) => ray p A r i k
  let y := fun (k : Fin 3) (r : ℝ) => ray p A r j k
  have hx (k : Fin 3) : ContDiffAt ℝ 4 (x k) 0 := raySmooth p A i k
  have hy (k : Fin 3) : ContDiffAt ℝ 4 (y k) 0 := raySmooth p A j k
  have H : coeff (rayDot p A i j) n =
      ∑ l ∈ Finset.range (n+1), (qdot (qchart p A i l) (qchart p A j (n-l))).real := by
    unfold rayDot; simp_rw [dotCoordinates]
    change coeff (fun r => x 0 r*y 0 r+x 1 r*y 1 r+x 2 r*y 2 r) n = _
    rw [coeff_add (((hx 0).mul (hy 0)).add ((hx 1).mul (hy 1))) ((hx 2).mul (hy 2)) n hn,
      coeff_add ((hx 0).mul (hy 0)) ((hx 1).mul (hy 1)) n hn,
      coeff_mul (hx 0) (hy 0) n hn, coeff_mul (hx 1) (hy 1) n hn, coeff_mul (hx 2) (hy 2) n hn,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have h₀ := Finset.mem_range.mp hl
    have hl' : l ≤ 4 := by omega
    have hr' : n-l ≤ 4 := by omega
    have ex (k : Fin 3) : coeff (x k) l = weightedCoord (qreal (qchart p A i l)) k :=
      rayCoeff p A i k l hl'
    have ey (k : Fin 3) : coeff (y k) (n-l) = weightedCoord (qreal (qchart p A j (n-l))) k :=
      rayCoeff p A j k (n-l) hr'
    rw [ex,ey,ex,ey,ex,ey,← dotCoordinates,weightedDot_eq,qdot_sound]
  rw [H]
  interval_cases n <;> simp [Finset.sum_range_succ,qedge] <;> ring

theorem rayEdge_smooth (p A : ℝ) (i j : Fin 7) (h : i < j) :
    ContDiffAt ℝ 4 (fun r => (1-rayDot p A i j r)⁻¹) 0 := by
  have h0 := rayDot_coeff p A i j 0 (by decide)
  rw [coeff_zero] at h0
  have hz : 1-rayDot p A i j 0 ≠ 0 := by
    rw [h0]
    have hq : (qs 1).real = 1 := by simp [qs,Surd.real,Surd.scalar]
    simpa [qden0,qedge,qchart,sub_eq_add_neg,hq] using qdenReal_ne i j h
  exact (contDiffAt_const.sub (rayDot_smooth p A i j)).inv hz

theorem rayEnergy_smooth (p A : ℝ) : ContDiffAt ℝ 4 (rayEnergy p A) 0 := by
  unfold rayEnergy Energy dot invOne
  simp only [one_div]
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact rayEdge_smooth p A i j (Finset.mem_filter.mp hj).2

theorem rayEnergy_coeff (p A : ℝ) (n : ℕ) (hn : n ≤ 4) :
    coeff (rayEnergy p A) n = qEnergyA p A n + qEnergyB p A n * root5 := by
  unfold rayEnergy Energy dot invOne
  simp only [one_div]
  have hh (i : Fin 7) :
      ∀ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        ContDiffAt ℝ 4 (fun r => (1-rayDot p A i j r)⁻¹) 0 :=
    fun j hj => rayEdge_smooth p A i j (Finset.mem_filter.mp hj).2
  refine (coeff_sum Finset.univ _ (fun i _ => ContDiffAt.sum (hh i)) n hn).trans ?_
  have he (i : Fin 7) :
      (∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        coeff (fun r => (1-rayDot p A i j r)⁻¹) n) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), (qresolvent p A i j n).real := by
    apply Finset.sum_congr rfl
    intro j hj
    exact qresolventCoefficient p A i j (Finset.mem_filter.mp hj).2
      (rayDot_smooth p A i j) (rayDot_coeff p A i j) n hn
  have hj (i : Fin 7) :
      coeff (fun r => ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (1-rayDot p A i j r)⁻¹) n =
      ∑ j ∈ Finset.univ.filter (fun j => i < j), (qresolvent p A i j n).real :=
    (coeff_sum _ _ (hh i) n hn).trans (he i)
  simp_rw [hj,Finset.sum_filter]
  have e (i j : Fin 7) :
      (if i<j then (qresolvent p A i j n).real else 0) =
        (if i<j then (qresolvent p A i j n).a else 0) +
          (if i<j then (qresolvent p A i j n).b else 0)*root5 := by
    split_ifs <;> simp [Surd.real]
  simp only [e,Finset.sum_add_distrib,Finset.sum_mul,qEnergyA,qEnergyB]

theorem rayCoeff_exact (p A : ℝ) (n : ℕ) (hn : n ≤ 4) :
    coeff (rayEnergy p A) n = if n=0 then 41/2 else if n=4 then quarticEnergy p A else 0 := by
  rw [rayEnergy_coeff p A n hn]
  interval_cases n <;> simp [quarticEnergy, (exactEnergy_0 p A).1, (exactEnergy_0 p A).2,
    (exactEnergy_1 p A).1,(exactEnergy_1 p A).2,(exactEnergy_2 p A).1,(exactEnergy_2 p A).2,
    (exactEnergy_3 p A).1,(exactEnergy_3 p A).2,(exactEnergy_4 p A).1,(exactEnergy_4 p A).2] <;> ring

theorem rayFourth (p A : ℝ) :
    iteratedDeriv 4 (rayEnergy p A) 0 = 24 * quarticEnergy p A := by
  have h := rayCoeff_exact p A 4 (by decide)
  simp [coeff,Nat.factorial] at h
  linarith

end Sphere.Proofs.M613Work
