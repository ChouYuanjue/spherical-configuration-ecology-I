import SphereTasks.Part5
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.Proofs.M578Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

lemma projected (h : X = parityProjection X) (i : Fin 8) (a : Fin 3) :
    X i a = cubeSigns i a * Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) := by
  have hi := congrFun h i
  rw [hi]
  fin_cases a <;> rfl

private lemma parity_nonneg (X : Points 8) (k : Fin 2) (a : Fin 3) :
    0 ≤ paritySq X k a := by
  unfold paritySq
  dsimp
  positivity

lemma parity_sum (u : UnitPoints X) (h : X = parityProjection X) (k : Fin 2) :
    ∑ a, paritySq X k a = 1 := by
  have norm (i : Fin 8) : ∑ a, (X i a)^2 = 1 := by
    simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,one_pow]
      using (show ‖X i‖^2 = 1 from by rw [u i,one_pow])
  fin_cases k
  · simpa [projected h,cubeSigns,Real.sq_sqrt (parity_nonneg _ _ _),Fin.sum_univ_three]
      using norm 0
  · simpa [projected h,cubeSigns,Real.sq_sqrt (parity_nonneg _ _ _),Fin.sum_univ_three]
      using norm 4

lemma cubeD_sum (u : UnitPoints X) (h : X = parityProjection X) :
    ∑ a, cubeD X a = 0 := by
  simp only [cubeD,Finset.sum_sub_distrib,parity_sum u h,sub_self]

private lemma inner_xyz (x y : E) :
    ⟪x,y⟫ = y 0 * x 0 + y 1 * x 1 + y 2 * x 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]

private lemma balanced_edges {a b c q : ℝ} (h₀ : -a + b + c = q) (h₁ : a + -b + c = q)
    (h₂ : a + b + -c = q) : a = q ∧ b = q ∧ c = q := by
  refine ⟨?_,?_,?_⟩ <;> linarith

private lemma contacts (h : allCubeContacts X q) (a : Fin 3) :
    paritySq X 0 a * paritySq X 1 a = q^2 := by
  have edge (j : Fin 8) (e : j = 5 ∨ j = 6 ∨ j = 7) : ⟪X 0,X j⟫ = q := by
    apply h.2
    rcases e with rfl|rfl|rfl <;>
      norm_num [inner_xyz,cubeRep,cubeSigns,xyz] <;>
      field_simp <;> norm_num [Real.sq_sqrt]
  have e₅ := edge 5 (by simp)
  have e₆ := edge 6 (by simp)
  have e₇ := edge 7 (by simp)
  norm_num [inner_xyz,projected h.1,cubeSigns] at e₅ e₆ e₇
  have p : Real.sqrt (paritySq X 0 a) * Real.sqrt (paritySq X 1 a) = q := by
    rw [mul_comm]
    obtain ⟨h₀,h₁,h₂⟩ := balanced_edges e₅ e₆ e₇
    fin_cases a
    · exact h₀
    · exact h₁
    · exact h₂
  rw [← p,mul_pow,Real.sq_sqrt (parity_nonneg _ _ _),Real.sq_sqrt (parity_nonneg _ _ _)]

/-- On each positive ray in the plane of differences, the sum of each pair is
monotone. The total of the three sums is fixed, so all three are fixed. -/
private lemma ordered_unique {u v w z n : Vec 3} {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (hu : ∀ i, 0 ≤ u i + v i) (hw : ∀ i, 0 ≤ w i + z i)
    (he : ∑ i, (u i + v i) = ∑ i, (w i + z i))
    (hp : ∀ i, u i * v i = w i * z i)
    (hx : ∀ i, u i - v i = r * n i) (hy : ∀ i, w i - z i = t * n i) :
    ∀ i, u i = w i ∧ v i = z i := by
  have hle (i) (_ : i ∈ Finset.univ) : u i + v i ≤ w i + z i := by
    have h : (u i - v i)^2 ≤ (w i - z i)^2 := by
      rw [hx,hy,mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ hr.le (hr.le.trans hrt)).mpr hrt) (sq_nonneg _)
    apply (sq_le_sq₀ (hu i) (hw i)).mp
    nlinarith only [hp i,h]
  intro i
  have hs := (Finset.sum_eq_sum_iff_of_le hle).mp he i (Finset.mem_univ _)
  have hd : u i - v i = w i - z i := by
    have hsq : (u i - v i)^2 = (w i - z i)^2 := by
      nlinarith only [hp i,congrArg (fun x : ℝ => x^2) hs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact h
    have hzero : (r+t) * n i = 0 := by linarith only [hx i,hy i,h]
    have ni := (mul_eq_zero.mp hzero).resolve_left (by linarith)
    rw [hx,hy,ni,mul_zero,mul_zero]
  constructor <;> linarith only [hs,hd]

/-- A contact solution is determined by its ray, also after a simultaneous
permutation of the axes and of the cube labels. -/
lemma shape_ray (ux : UnitPoints X) (uy : UnitPoints Y) (cx : allCubeContacts X q)
    (cy : allCubeContacts Y q) {n : Vec 3} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (τ : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 8))
    (hs : ∀ i a, cubeSigns i a = cubeSigns (σ i) (τ a))
    (hk : ∀ i, (σ i).val < 4 ↔ i.val < 4)
    (hx : cubeD X = r • n) (hy : ∀ a, cubeD Y (τ a) = t * n a) :
    shape X = shape Y := by
  let u := paritySq X 0
  let v := paritySq X 1
  let w := fun i => paritySq Y 0 (τ i)
  let z := fun i => paritySq Y 1 (τ i)
  have hu (i) : 0 ≤ u i + v i := add_nonneg (parity_nonneg _ _ _) (parity_nonneg _ _ _)
  have hw (i) : 0 ≤ w i + z i := add_nonneg (parity_nonneg _ _ _) (parity_nonneg _ _ _)
  have he : ∑ i, (u i + v i) = ∑ i, (w i + z i) := by
    simp only [u,v,w,z,Finset.sum_add_distrib,Equiv.sum_comp τ,
      parity_sum ux cx.1,parity_sum uy cy.1]
  have hp (i) : u i * v i = w i * z i := (contacts cx i).trans (contacts cy (τ i)).symm
  have hx' (i) : u i - v i = r * n i := congrFun hx i
  have hy' (i) : w i - z i = t * n i := hy i
  have heq : ∀ i, u i = w i ∧ v i = z i := by
    rcases le_total r t with h|h
    · exact ordered_unique hr h hu hw he hp hx' hy'
    · intro i
      obtain ⟨h₀,h₁⟩ := ordered_unique ht h hw hu he.symm (fun j => (hp j).symm) hy' hx' i
      exact ⟨h₀.symm,h₁.symm⟩
  have eq (k : Fin 2) (i) : paritySq X k i = paritySq Y k (τ i) := by
    fin_cases k
    · exact (heq i).1
    · exact (heq i).2
  refine (shape_eq_iff _ _).mpr ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ τ.symm,σ,fun i => ?_⟩
  ext a
  change X i a = Y (σ i) (τ a)
  rw [projected cx.1,projected cy.1,hs,eq]
  simp only [hk]

lemma shape_same_ray (ux : UnitPoints X) (uy : UnitPoints Y)
    (cx : allCubeContacts X q) (cy : allCubeContacts Y q)
    {n : Vec 3} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hx : cubeD X = r • n) (hy : cubeD Y = t • n) : shape X = shape Y :=
  shape_ray ux uy cx cy hr ht (Equiv.refl _) (Equiv.refl _)
    (fun _ _ => rfl) (fun _ => Iff.rfl) hx (fun a => congrFun hy a)

end Sphere.Proofs.M578Work
