import SphereWork.M613.Data

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Real
open scoped RealInnerProductSpace BigOperators Topology

theorem subIndex (j : Fin 5) : (pentRingIndex j.val).val-2 = j.val := by
  change 2+j.val%5-2 = j.val
  rw [Nat.mod_eq_of_lt j.isLt]
  omega

theorem C_real (j : Fin 5) : (qC j).real = cos (θ j.val) := by
  rw [(theta_fin j).1]
  fin_cases j <;> simp [qC,qs,Surd.scalar,Surd.real,C1,C2] <;> ring

private theorem qSin_real (j : Fin 5) :
    (qSin j).real = (![0,1,2*C1,-2*C1,-1] : Fin 5 → ℝ) j := by
  fin_cases j <;> simp [qSin,qs,Surd.scalar,Surd.real,C1] <;> ring

theorem S_real (j : Fin 5) : sinStep*(qSin j).real = sin (θ j.val) := by
  rw [qSin_real,(theta_fin j).2]

private theorem qbRing (j : Fin 5) : weightedCoord (qreal (qb (pentRingIndex j.val))) =
    bipyramid (pentRingIndex j.val) := by
  rw [ringPoint,qb,if_neg (ringIndex_ne_zero _),if_neg (ringIndex_ne_one _)]
  have e : (⟨((pentRingIndex j.val).val-2)%5,by omega⟩ : Fin 5) = j := by
    apply Fin.ext
    change ((pentRingIndex j.val).val-2)%5 = j.val
    rw [subIndex,Nat.mod_eq_of_lt j.isLt]
  rw [e]
  simp only [weightedCoord,qreal,qv,qs,Surd.real_scalar]
  rw [C_real,S_real]

theorem decomposeIndex (i : Fin 7) (hi : ¬i.val<2) :
    ∃ j : Fin 5, i = pentRingIndex j.val := by
  refine ⟨⟨i.val-2,by omega⟩,?_⟩
  apply Fin.ext
  change i.val = 2+(i.val-2)%5
  omega

theorem qbSound (i : Fin 7) : weightedCoord (qreal (qb i)) = bipyramid i := by
  by_cases h : i.val<2
  · have hi : i=0 ∨ i=1 := by
      rcases i with ⟨k,hk⟩; norm_num at h
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp
    rcases hi with rfl|rfl <;> simp [qb,qv,qreal,qs,weightedCoord,bipyramid,xyz]
  · obtain ⟨j,rfl⟩ := decomposeIndex i h
    exact qbRing j

theorem pairNonzero (i j : Fin 7) (h : i < j) :
    (qden0 i j).a^2 - 5*(qden0 i j).b^2 ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.lt_def] at h <;>
    norm_num [qden0,qdot,qb,qv,qC,qSin,qS2,qs,Surd.scalar]

theorem qdenReal_ne (i j : Fin 7) (h : i < j) : (qden0 i j).real ≠ 0 := by
  intro z
  have hNorm : (qden0 i j).real * ((qden0 i j).a - (qden0 i j).b * root5) =
      (qden0 i j).a^2-5*(qden0 i j).b^2 := by
    unfold Surd.real
    linear_combination -((qden0 i j).b^2)*root5_sq
  rw [z,zero_mul] at hNorm
  exact pairNonzero i j h hNorm.symm

end Sphere.Proofs.M613Work
