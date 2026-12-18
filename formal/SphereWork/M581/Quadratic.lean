import SphereWork.M581.Stationarity
import SphereWork.M581.Kernel

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks Filter Module
open scoped Topology BigOperators RealInnerProductSpace

noncomputable section

def edgeB (X u : Points 8) (i j : Fin 8) :=
  2*⟪u i,u j⟫ - ⟪X i,X j⟫ * (‖u i‖^2 + ‖u j‖^2)

def quadTerm (f : ℝ → ℝ) (X : Points 8) (q : ℝ) (y u : Points 8) (i j : Fin 8) :=
  iteratedDeriv 2 f ⟪X i,X j⟫ * edgeD X u i j ^ 2 + lagCoeff f X q y i j * edgeB X u i j

def quad (f : ℝ → ℝ) (X : Points 8) (q : ℝ) (y u : Points 8) :=
  sumEdges (quadTerm f X q y u)

theorem edgeB_self {X : Points 8} (hx : UnitPoints X) (v : Points 8) (i : Fin 8) :
    edgeB X v i i = 0 := by
  rw [edgeB,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx i]
  ring

theorem tangent_by_diagonal {X z : Points 8} (h : ∀ i, edgeD X z i i = 0) :
    Tangent X z := by
  intro i
  have he := h i
  rw [edgeD,real_inner_comm (X i) (z i)] at he
  linarith

private theorem skew_diff {X u v : Points 8} {c : ℝ} {A : E →ₗ[ℝ] E}
    (hA : ∀ x y : E, ⟪A x,y⟫ + ⟪x,A y⟫ = 0)
    (hv : ∀ i, v i = c • u i + A (X i)) (i j : Fin 8) :
    edgeD X v i j = c * edgeD X u i j := by
  simp only [edgeD,hv,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  linear_combination hA (X i) (X j)

/- The acceleration correction removes the mixed and pure spin terms.
   Its tangency follows by evaluating the second-order identity on the
   diagonal, so the radial force balance cancels its first variation. -/
private def correction (X u v : Points 8) (c : ℝ) (A : E →ₗ[ℝ] E) : Points 8 :=
  fun i => (-2*c) • A (u i) - A (A (X i)) - (‖v i‖^2 - c^2*‖u i‖^2) • X i

private theorem skew_second {X u v : Points 8} {c : ℝ} {A : E →ₗ[ℝ] E}
    (hA : ∀ x y : E, ⟪A x,y⟫ + ⟪x,A y⟫ = 0)
    (hv : ∀ i, v i = c • u i + A (X i)) (i j : Fin 8) :
    edgeB X v i j = c^2 * edgeB X u i j + edgeD X (correction X u v c A) i j := by
  simp only [edgeB,edgeD,correction,hv,inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right]
  linear_combination 2*c*hA (u i) (X j) + 2*c*hA (X i) (u j) +
    hA (A (X i)) (X j) + hA (X i) (A (X j))

theorem quad_scale {f : ℝ → ℝ} {X u v y : Points 8} {q c : ℝ} {A : E →ₗ[ℝ] E}
    (hx : UnitPoints X) (hb : balanced f X q y)
    (hA : ∀ x y : E, ⟪A x,y⟫ + ⟪x,A y⟫ = 0)
    (hv : ∀ i, v i = c • u i + A (X i)) :
    quad f X q y v = c^2 * quad f X q y u := by
  let z := correction X u v c A
  have hz : Tangent X z := by
    apply tangent_by_diagonal
    intro i
    have h := skew_second hA hv i i
    rw [edgeB_self hx,edgeB_self hx,mul_zero,zero_add] at h
    exact h.symm
  have he (i j : Fin 8) : quadTerm f X q y v i j =
      c^2 * quadTerm f X q y u i j + lagCoeff f X q y i j * edgeD X z i j := by
    unfold quadTerm z
    rw [skew_diff hA hv,skew_second hA hv]
    ring
  unfold quad
  rw [← add_zero (c^2 * sumEdges _),← hb z hz]
  simp only [sumEdges,he,Finset.sum_add_distrib,Finset.mul_sum]

theorem quad_positive {f : ℝ → ℝ} {X y u : Points 8} {q : ℝ}
    (hx : UnitPoints X) (hc : Centered X) (hq : 0 < q) (hql : q < 1)
    (hn : (activeAt X q).ncard = 12) (hrank : centeredContactRank X q = 9)
    (hb : balanced f X q y) (hu : u ∈ contactKernel X q) (hp : 0 < quad f X q y u)
    {v : Points 8} (hv : v ∈ contactKernel X q) (hv' : ¬ Rotational X v) :
    0 < quad f X q y v := by
  have hu' : ¬ Rotational X u := by
    rintro ⟨A,hA,ha⟩
    have he : ∀ i, u i = (0:ℝ) • u i + A (X i) := by simp [ha]
    have h := quad_scale hx hb hA he
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at h
    exact (ne_of_gt hp) h
  obtain ⟨c,w,hnz,rfl⟩ := kernel_decompose hx hc hq hql hn hrank hu hu' hv hv'
  have he : ∀ i, (c • u + spinVel X w) i = c • u i + spin w (X i) := fun _ => rfl
  rw [quad_scale hx hb (spin_skew w) he]
  exact mul_pos (sq_pos_of_ne_zero hnz) hp

theorem positive_of_quad {f : ℝ → ℝ} {X y : Points 8} {q : ℝ}
    (ht : Tangent X y) (hc : Centered y) (hb : balanced f X q y)
    (hp : ∀ v ∈ contactKernel X q, ¬ Rotational X v → 0 < quad f X q y v) :
    centeredPositive X q f := by
  refine ⟨y,ht,hc,?_⟩
  dsimp only
  constructor
  · intro v htv _
    refine Eq.trans ?_ (hb v htv)
    unfold firstVar sumEdges
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : i < j <;> simp [lagCoeff,weight,hi,add_mul]
  · intro v htv hcv hnr he
    apply (hp v (mem_contactKernel.mpr ⟨htv,hcv,he⟩) hnr).trans_eq
    unfold quad sumEdges secondVar
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : i < j
    · by_cases hq : ⟪X i,X j⟫ = q
      · simp only [quadTerm,edgeB,lagCoeff,weight,hi,hq,ite_true,and_self]
        ring
      · simp [quadTerm,edgeB,lagCoeff,weight,hi,hq]
    · simp [hi]

end
end Sphere.Proofs.M581Work
