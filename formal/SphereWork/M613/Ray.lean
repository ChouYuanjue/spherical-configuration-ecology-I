import SphereWork.M613.Rational
import SphereWork.M613.RayInput

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Real
open scoped RealInnerProductSpace BigOperators Topology

private theorem qhRing (j : Fin 5) : weightedCoord (qreal (qh (pentRingIndex j.val))) =
    criticalMode (1,0) (pentRingIndex j.val) := by
  rw [modePoint,qh,if_neg (ringIndex_not_pole _)]
  have e : (⟨(2*((pentRingIndex j.val).val-2))%5,by omega⟩ : Fin 5) =
      ⟨(2*j.val)%5,by omega⟩ := by
    apply Fin.ext
    change (2*((pentRingIndex j.val).val-2))%5 = (2*j.val)%5
    rw [subIndex]
  rw [e]
  have hp : 2*θ j.val = θ (2*j.val) := by unfold θ; push_cast; ring
  rw [hp,ring_θ_mod (2*j.val),cos_add_nat_mul_two_pi]
  simp [weightedCoord,qreal,qv,C_real,qs,Surd.real_scalar]

private theorem qkRing (p A : ℝ) (j : Fin 5) :
    weightedCoord (qreal (qk p A (pentRingIndex j.val))) =
      quarticResponse p A 1 (pentRingIndex j.val) := by
  rw [qk,if_neg (ringIndex_not_pole _),quarticResponse,if_neg (ringIndex_not_pole _)]
  have e : (⟨((pentRingIndex j.val).val-2)%5,by omega⟩ : Fin 5) = j := by
    apply Fin.ext
    change ((pentRingIndex j.val).val-2)%5 = j.val
    rw [subIndex,Nat.mod_eq_of_lt j.isLt]
  rw [e,subIndex]
  change weightedCoord (qreal (qv _ _ _)) =
    (p*1^2*sin (θ j.val)) • xyz (-sin (θ j.val)) (cos (θ j.val)) 0
  apply PiLp.ext
  intro a
  fin_cases a
  · simp [weightedCoord,qreal,qv,xyz,qs]
    rw [← S_real j]
    linear_combination -(p*(qSin j).real^2)*sinStep_sq
  · simp [weightedCoord,qreal,qv,xyz,qs,C_real]
    rw [← S_real j]
    ring
  · simp [weightedCoord,qreal,qv,xyz,qs]

theorem qhSound (i : Fin 7) :
    weightedCoord (qreal (qh i)) = criticalMode (1,0) i := by
  by_cases h : i.val<2
  · simp [qh,qv,qreal,qs,weightedCoord,criticalMode,h,xyz]
  · obtain ⟨j,rfl⟩ := decomposeIndex i h
    exact qhRing j

theorem qkSound (p A : ℝ) (i : Fin 7) :
    weightedCoord (qreal (qk p A i)) = quarticResponse p A 1 i := by
  by_cases h : i.val<2
  · simp [qk,qv,qreal,qs,weightedCoord,quarticResponse,h,xyz]
  · obtain ⟨j,rfl⟩ := decomposeIndex i h
    exact qkRing p A j

private theorem modeOrth (p A : ℝ) (i : Fin 7) :
    ⟪criticalMode (1,0) i,quarticResponse p A 1 i⟫ = 0 := by
  by_cases h : i.val<2 <;> simp [criticalMode,quarticResponse,h,xyz,dotCoordinates]

theorem rayChart (p A r : ℝ) (i : Fin 7) (j : Fin 3) :
    ray p A r i j = chartRational (bipyramid i j) (criticalMode (1,0) i j)
      (quarticResponse p A 1 i j) ((qdot (qh i) (qh i)).real) ((qdot (qk p A i) (qk p A i)).real) r := by
  let h := criticalMode (1,0) i
  let k := quarticResponse p A 1 i
  have H : ‖h‖^2 = (qdot (qh i) (qh i)).real := by
    dsimp only [h]
    rw [← real_inner_self_eq_norm_sq, ← qhSound i, weightedDot_eq, qdot_sound]
  have K : ‖k‖^2 = (qdot (qk p A i) (qk p A i)).real := by
    dsimp only [k]
    rw [← real_inner_self_eq_norm_sq, ← qkSound p A i, weightedDot_eq, qdot_sound]
  have n : ‖r • h + r^2 • k‖^2 = r^2*‖h‖^2 + r^4*‖k‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    have ho : ⟪h,k⟫ = 0 := modeOrth p A i
    rw [real_inner_comm h k,ho,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  simp only [ray,pentChart]
  rw [rayMode r i,rayResponse p A r i]
  change _ = chartRational (bipyramid i j) (h j) (k j) _ _ r
  rw [n,H,K]
  simp only [chartRational,PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [div_eq_inv_mul]
  ring

theorem raySmooth (p A : ℝ) (i : Fin 7) (j : Fin 3) :
    ContDiffAt ℝ 4 (fun r => ray p A r i j) 0 := by
  simp_rw [rayChart]
  exact chartRational_smooth _ _ _ _ _

private theorem qscaleSound (a : Surd) (x : QVec) :
    weightedCoord (qreal (qscale a x)) = a.real • weightedCoord (qreal x) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [qscale,weightedCoord,qreal,xyz] <;> ring

private theorem qaddSound (x y : QVec) :
    weightedCoord (qreal (qadd x y)) = weightedCoord (qreal x) + weightedCoord (qreal y) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [qadd,weightedCoord,qreal,xyz] <;> ring

theorem rayCoeff (p A : ℝ) (i : Fin 7) (j : Fin 3) (n : ℕ) (hn : n ≤ 4) :
    coeff (fun r => ray p A r i j) n = weightedCoord (qreal (qchart p A i n)) j := by
  simp_rw [rayChart]
  rw [chartRational_coeff _ _ _ _ _ n hn]
  interval_cases n <;>
    simp [qchart,qscaleSound,qaddSound,qbSound,qhSound,qkSound,qs,chartScalar,
      PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] <;> ring <;> simp

end Sphere.Proofs.M613Work
