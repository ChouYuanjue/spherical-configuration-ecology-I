import SphereWork.M434.Rigidity
import SphereTasks.Part4
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

namespace Sphere.M434Plane
open Sphere.Tasks Sphere.M434Geometry
open Real
open scoped RealInnerProductSpace
noncomputable section

def eqIndex (i : Fin 5) : Fin 7 := ⟨i.val+2,by omega⟩
theorem eqIndex_ne_zero (i : Fin 5) : eqIndex i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [eqIndex] at this
theorem eqIndex_ne_one (i : Fin 5) : eqIndex i ≠ 1 := by
  intro h; have hh := congrArg Fin.val h; change i.val+2=1 at hh; omega

theorem arrange {X : Points 7} (hc : fiveCircle X) :
    ∃ (σ : Equiv.Perm (Fin 7)) (e : E), ‖e‖ = 1 ∧
      ∀ i : Fin 5, ⟪e,(X ∘ σ) (eqIndex i)⟫ = 0 := by
  classical
  obtain ⟨e,he,h⟩ := hc
  let S : Set (Fin 7) := {i | ⟪X i,e⟫ = 0}
  have hS : 5 ≤ S.toFinset.card := by
    rwa [←Set.ncard_eq_toFinset_card']
  obtain ⟨T,hT,hT5⟩ := Finset.exists_subset_card_eq hS
  have hTc : Tᶜ.card = 2 := by rw [Finset.card_compl,hT5];rfl
  obtain ⟨p,q,hpq,hpair⟩ := Finset.card_eq_two.mp hTc
  refine ⟨pairPerm p q,e,he,fun i => ?_⟩
  let k := pairPerm p q (eqIndex i)
  have hn := pairPerm_ne_of_ne hpq (eqIndex_ne_zero i) (eqIndex_ne_one i)
  have hk : k ∈ T := by
    by_contra h
    have hh : k ∈ Tᶜ := Finset.mem_compl.mpr h
    rw [hpair] at hh
    exact (show k ≠ p ∧ k ≠ q from hn).elim fun a b => by simpa [a,b] using hh
  have hmem : k ∈ S := Set.mem_toFinset.mp (hT hk)
  rw [real_inner_comm]
  exact hmem

theorem unitinner {x : E} (h : ‖x‖ = 1) : ⟪x,x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,h,one_pow]

theorem trigOfSq {p q : ℝ} (h : p^2+q^2=1) :
    ∃ a : ℝ, cos a=p ∧ sin a=q := by
  let z : ℂ := ⟨p,q⟩
  have hn : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change p*p+q*q=1^2
    nlinarith
  exact ⟨z.arg,by simpa [hn,z] using Complex.norm_mul_cos_arg z,
    by simpa [hn,z] using Complex.norm_mul_sin_arg z⟩

/-- Coordinates adapted to the projected midpoint. The auxiliary radius is
bounded by half the pole-pair chord quantity even when the projection vanishes. -/
theorem planarize {Y : Points 7} (hy : Configuration Y) (e : E) (he : ‖e‖=1)
    (hE : ∀ i : Fin 5, ⟪e,Y (eqIndex i)⟫=0) :
    ∃ (r : ℝ) (θ : Fin 5 → ℝ), 0 ≤ r ∧ r ≤ 1 ∧
      2*r^2 ≤ 1+⟪Y 0,Y 1⟫ ∧
      (∀ i j, ⟪Y (eqIndex i),Y (eqIndex j)⟫=cos (θ i-θ j)) ∧
      ∀ i, (⟪Y 0,Y (eqIndex i)⟫+⟪Y 1,Y (eqIndex i)⟫)/2=r*cos (θ i) := by
  let m : E := (1/2 : ℝ) • (Y 0+Y 1)
  let z := ⟪e,m⟫
  let w := m-z • e
  have hee := unitinner he
  have hew : ⟪e,w⟫=0 := by simp [w,z,inner_sub_right,inner_smul_right,he]
  let r := ‖w‖
  obtain ⟨u,hu,heu,hw⟩ : ∃ u : E, ‖u‖=1 ∧ ⟪e,u⟫=0 ∧ w=r • u := by
    by_cases hz : w=0
    · exact ⟨Y (eqIndex 0),hy.2 _,hE 0,by simp [r,hz]⟩
    · have hn := norm_pos_iff.mpr hz
      refine ⟨(‖w‖⁻¹ : ℝ) • w,?_,?_,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      · simp [inner_smul_right,hew]
      · simp [r,smul_smul,hn.ne']
  let v := cross e u
  have hf : OrthoFrame e u v := (complete_from_two e u hee (unitinner hu) heu).1
  have heq (i : Fin 5) : (⟪u,Y (eqIndex i)⟫)^2+(⟪v,Y (eqIndex i)⟫)^2=1 := by
    have := hf.parseval (Y (eqIndex i)) (Y (eqIndex i))
    rw [hE i,unitinner (hy.2 _)] at this
    nlinarith
  choose θ hθ using fun i => trigOfSq (heq i)
  have hw2 : ⟪w,w⟫=r^2 := by rw [real_inner_self_eq_norm_sq]
  have hm2 : 2*⟪m,m⟫=1+⟪Y 0,Y 1⟫ := by
    simp only [m,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
      unitinner (hy.2 0),unitinner (hy.2 1),real_inner_comm (Y 1) (Y 0)]
    ring
  have hw2' : ⟪w,w⟫=⟪m,m⟫-z^2 := by
    simp only [w,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hee]
    unfold z
    rw [real_inner_comm m e]
    ring
  have hr2 : 2*r^2 ≤ 1+⟪Y 0,Y 1⟫ := by nlinarith [sq_nonneg z]
  have hpt : ⟪Y 0,Y 1⟫ ≤ 1 := by simpa [hy.2] using real_inner_le_norm (Y 0) (Y 1)
  refine ⟨r,θ,norm_nonneg _,by nlinarith [norm_nonneg w],hr2,?_,?_⟩
  · intro i j
    rw [cos_sub,(hθ i).1,(hθ j).1,(hθ i).2,(hθ j).2]
    have hh := hf.parseval (Y (eqIndex i)) (Y (eqIndex j))
    simpa [hE] using hh.symm
  · intro i
    rw [(hθ i).1]
    have hz0 : ⟪w,Y (eqIndex i)⟫=⟪m,Y (eqIndex i)⟫ := by
      simp [w,inner_sub_left,real_inner_smul_left,hE]
    rw [hw,real_inner_smul_left] at hz0
    simp only [m,real_inner_smul_left,inner_add_left] at hz0
    linarith
end
end Sphere.M434Plane
