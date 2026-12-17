import SphereTasks.Part1A
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory

namespace M106
open Real
noncomputable section

private def angle {m : ℕ} (j : Fin m) : ℝ := j.val * (2*π / m)

private theorem angle_range {m : ℕ} (j : Fin m) : angle j ∈ Set.Ico 0 (2*π) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  unfold angle
  constructor
  · positivity
  · rw [← mul_div_assoc, div_lt_iff₀ hm, mul_comm (j.val : ℝ)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast j.isLt) (by positivity)

private theorem rot_inj {m : ℕ} (x : E) (h : Fin m → ℝ)
    (hne : ¬ (x 0 = 0 ∧ x 1 = 0)) :
    Function.Injective (fun j : Fin m => turn (angle j) 1 (h j) x) := by
  intro i j heq
  have e₁ := congrArg (fun y : E => y 0) heq
  have e₂ := congrArg (fun y : E => y 1) heq
  simp [turn,xyz] at e₁ e₂
  have positive : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases not_and_or.mp hne with a|b
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero a) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero b)
  have ec : cos (angle i) = cos (angle j) := by
    apply mul_right_cancel₀ positive.ne'
    linear_combination x 0 * e₁ + x 1 * e₂
  have es : sin (angle i) = sin (angle j) := by
    apply mul_right_cancel₀ positive.ne'
    linear_combination x 0 * e₂ - x 1 * e₁
  have ai := angle_range i
  have aj := angle_range j
  have ea : angle i - angle j = 0 := by
    apply (cos_eq_one_iff_of_lt_of_lt (by linarith [ai.1,aj.2])
      (by linarith [ai.2,aj.1])).mp
    rw [cos_sub,ec,es]
    nlinarith only [cos_sq_add_sin_sq (angle j)]
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have ij : (i.val : ℝ) = j.val :=
    mul_right_cancel₀ (by positivity : 2*π / m ≠ 0) (sub_eq_zero.mp ea)
  exact Fin.ext (by exact_mod_cast ij)

private theorem orbit_exhaust {m : ℕ} {G : Set (E → E)} {x : E}
    (h : Fin m → ℝ) (rot : ∀ j, turn (angle j) 1 (h j) ∈ G)
    (hne : ¬ (x 0 = 0 ∧ x 1 = 0))
    (hc : (orbit G x).ncard ≤ m) (hf : (orbit G x).Finite) :
    Set.range (fun j : Fin m => turn (angle j) 1 (h j) x) = orbit G x := by
  apply Set.eq_of_subset_of_ncard_le _ _ hf
  · rintro _ ⟨j,rfl⟩
    exact ⟨_,rot j,rfl⟩
  · rw [Set.ncard_range_of_injective (rot_inj x h hne), Nat.card_fin]
    exact hc

private theorem coords (x : E) : x = xyz (x 0) (x 1) (x 2) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private theorem unit_sq {x : E} (h : ‖x‖ = 1) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have h' := EuclideanSpace.norm_sq_eq x
  rw [h] at h'
  simp [Fin.sum_univ_succ] at h'
  linarith

private theorem axis {m : ℕ} {G : Set (E → E)} {x : E}
    (h : Fin m → ℝ) (rot : ∀ j, turn (angle j) 1 (h j) ∈ G)
    (hx : ‖x‖ = 1) (hc : (orbit G x).ncard < m) (hf : (orbit G x).Finite) :
    x = xyz 0 0 1 ∨ x = xyz 0 0 (-1) := by
  have ha : x 0 = 0 ∧ x 1 = 0 := by
    by_contra hne
    rw [← orbit_exhaust h rot hne hc.le hf,
      Set.ncard_range_of_injective (rot_inj x h hne),Nat.card_fin] at hc
    exact (lt_irrefl _) hc
  have e := unit_sq hx
  rw [ha.1,ha.2] at e
  have h2 : x 2 = 1 ∨ x 2 = -1 := by
    have : (x 2 - 1)*(x 2+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with hz|hz
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have c := coords x
  rw [ha.1,ha.2] at c
  rcases h2 with h2|h2
  · left; rwa [h2] at c
  · right; rwa [h2] at c
private def spin (c s : ℝ) : E →ₗ[ℝ] E where
  toFun p := xyz (c*p 0 - s*p 1) (s*p 0 + c*p 1) (p 2)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

private theorem frame (c s : ℝ) (h : c^2+s^2=1) :
    ∃ Q : O, ∀ x y z, Q (xyz x y z) = xyz (c*x-s*y) (s*x+c*y) z := by
  have isom : ∀ x : E, ‖spin c s x‖ = ‖x‖ := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [spin,xyz,Fin.sum_univ_succ]
    linear_combination (x 0 ^ 2+x 1 ^ 2)*h
  let R : E →ₗᵢ[ℝ] E := ⟨spin c s,isom⟩
  exact ⟨R.toLinearIsometryEquiv rfl,fun _ _ _ => rfl⟩

private theorem rot_mem (j : Fin 5) : turn (angle j) 1 1 ∈ D5h := by
  refine ⟨j,1,1,Or.inl rfl,Or.inl rfl,?_⟩
  norm_num [angle]

private theorem poles {x : E} (hx : ‖x‖ = 1) (hc : (orbit D5h x).ncard = 2) :
    ∀ y ∈ orbit D5h x, y = xyz 0 0 1 ∨ y = xyz 0 0 (-1) := by
  have ax := axis (fun _ : Fin 5 => 1) rot_mem hx (by omega)
    (Set.finite_of_ncard_ne_zero (by omega))
  rintro _ ⟨_,⟨j,s,h,_,hh,rfl⟩,rfl⟩
  rcases ax with rfl|rfl <;> rcases hh with rfl|rfl <;> simp [turn,xyz]

private theorem equator {x : E} (hx : ‖x‖ = 1) (hc : (orbit D5h x).ncard = 5) :
    x 2 = 0 ∧ x 0 ^ 2+x 1 ^ 2=1 ∧
    ∀ y ∈ orbit D5h x, ∃ j : Fin 5, turn (angle j) 1 1 x = y := by
  have notaxis : ¬ (x 0 = 0 ∧ x 1 = 0) := by
    rintro ⟨h0,h1⟩
    let poles := fun z : Bool => xyz 0 0 (if z then x 2 else -x 2)
    have sub : orbit D5h x ⊆ Set.range poles := by
      rintro _ ⟨_,⟨j,s,h,_,hh,rfl⟩,rfl⟩
      rcases hh with rfl|rfl
      · exact ⟨true,by simp [poles,turn,h0,h1]⟩
      · exact ⟨false,by simp [poles,turn,h0,h1]⟩
    have hle := Set.ncard_le_ncard sub
    have hl : (Set.range poles).ncard ≤ 2 := by
      rw [show Set.range poles = {poles true,poles false} by
        ext y
        simp [or_comm]]
      exact le_trans (Set.ncard_insert_le _ _) (by simp)
    omega
  have all := orbit_exhaust (fun _ : Fin 5 => 1) rot_mem notaxis hc.le
    (Set.finite_of_ncard_ne_zero (by omega))
  have hor : turn 0 1 (-1) x ∈ orbit D5h x := by
    refine ⟨_,⟨0,1,-1,Or.inl rfl,Or.inr rfl,?_⟩,rfl⟩
    simp
  rw [← all] at hor
  obtain ⟨j,hj⟩ := hor
  have hz := congrArg (fun v : E => v 2) hj
  simp [turn,xyz] at hz
  have hzero : x 2 = 0 := by linarith
  have hsq := unit_sq hx
  rw [hzero] at hsq
  refine ⟨hzero,by linarith,?_⟩
  intro y hy
  rw [← all] at hy
  exact hy
private theorem canonical (Y : Points 7) (hY : Configuration Y)
    (ho : OrbitSizes Y D5h [2,5]) : shape Y = shape bipyramid := by
  obtain ⟨P,hP,hcover⟩ := ho
  have unit (j) : ‖P j‖ = 1 := by
    obtain ⟨i,hi⟩ := (hP j).1
    rw [← hi,hY.2]
  have hp := poles (unit 0) (hP 0).2
  obtain ⟨hz,hs,hq⟩ := equator (unit 1) (hP 1).2
  obtain ⟨Q,hQ⟩ := frame (P 1 0) (P 1 1) hs
  have cover (i : Fin 7) : ∃ j, Y i = Q (bipyramid j) := by
    obtain ⟨j,hj,_⟩ := hcover (Y i) ⟨i,rfl⟩
    change Fin 2 at j
    fin_cases j
    · rcases hp (Y i) hj with h|h
      · exact ⟨0,by simp [bipyramid,hQ,h]⟩
      · exact ⟨1,by simp [bipyramid,hQ,h]⟩
    · obtain ⟨k,hk⟩ := hq (Y i) hj
      let j : Fin 7 := ⟨k.val+2,by omega⟩
      have hj' : bipyramid j = polar 0 (angle k) := by
        norm_num [bipyramid,j,angle,show k.val + 2 ≠ 1 by omega]
      refine ⟨j,?_⟩
      rw [← hk,hj']
      simp [turn,polar,hQ,hz,mul_comm,add_comm]
  choose σ hσ using cover
  have hinj : Function.Injective σ := by
    intro i j h
    exact hY.1 ((hσ i).trans (by rw [h,← hσ j]))
  exact (shape_eq_iff _ _).mpr
    ⟨Q,Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj),hσ⟩

end
end M106

theorem verifiedM106 (hM102 : M102) : M106 := by
  have classify : ∀ X : Points 7, Configuration X → HasType X D5h [2,5] →
      shape X = shape bipyramid := by
    intro X hc ht
    obtain ⟨Q,hQ⟩ := ht.1
    let Y : Points 7 := fun i => Q (X i)
    have sh : shape Y = shape X :=
      (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩
    have hy : Configuration Y :=
      ⟨Q.injective.comp hc.1,fun i => (Q.norm_map _).trans (hc.2 i)⟩
    have ho := ((hM102.1 7 X Y sh.symm D5h [2,5]).mp ht).2
    change FullGroup Y = D5h at hQ
    rw [hQ] at ho
    exact sh.symm.trans (M106.canonical Y hy ho)
  let T := Shapes (fun X : Points 7 => HasType X D5h [2,5])
  have exactShape : ∀ p ∈ T, p = shape bipyramid := by
    rintro p ⟨X,hx,ht,rfl⟩
    exact classify X hx ht
  have thin : T.Subsingleton :=
    fun _ hp _ hq => (exactShape _ hp).trans (exactShape _ hq).symm
  refine ⟨classify,?_,?_⟩
  · exact le_of_eq (by simpa using thin.dimH_zero)
  · intro p hp
    refine ⟨Set.univ,isOpen_univ,?_⟩
    rw [Set.univ_inter]
    exact Set.ext fun x => ⟨fun hx => thin hx hp, fun hx => (Set.mem_singleton_iff.mp hx).symm ▸ hp⟩

end Sphere.Proofs
