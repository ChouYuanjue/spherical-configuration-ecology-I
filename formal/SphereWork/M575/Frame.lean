/- The ordered pair sum follows the relabeling argument in
   SphereWork/M506/Move.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0.
   Here the kernel is squared inner product and the diagonal is retained. -/
import SphereWork.M575.Covariance

noncomputable section
namespace Sphere.Proofs.M575Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

def radius (A : Vec 3) : ℝ := ∑ i, A i ^ 2
def scaledA (ε : ℝ) (Y : Points 8) : Vec 3 := (1/ε) • cubeA Y
def scaledD (ε : ℝ) (Y : Points 8) : Vec 3 := (1/Real.sqrt ε) • cubeD Y

lemma scaledA_val (Y : Points 8) (ε : ℝ) (i) : scaledA ε Y i = cubeA Y i / ε := by
  rw [scaledA,Pi.smul_apply,smul_eq_mul]
  ring

lemma scaledD_val (Y : Points 8) (ε : ℝ) (i) :
    scaledD ε Y i = cubeD Y i / Real.sqrt ε := by
  rw [scaledD,Pi.smul_apply,smul_eq_mul]
  ring

lemma cubeA_val (Y : Points 8) {ε : ℝ} (he : 0 < ε) (i) :
    cubeA Y i = ε * scaledA ε Y i := by
  rw [scaledA_val,mul_div_cancel₀ _ he.ne']

/-- Put the eight diagonal terms back before changing labels. -/
private lemma full_moment (u : UnitPoints Y) :
    2 * moment Y 2 + 8 = ∑ i, ∑ j, ⟪Y i,Y j⟫ ^ 2 := by
  let f (i j : Fin 8) := if i < j then ⟪Y i,Y j⟫ ^ 2 else 0
  have e : moment Y 2 = ∑ i, ∑ j, f i j := by
    simp only [moment,Energy,dot,f,Finset.sum_filter]
  have term (i j : Fin 8) :
      ⟪Y i,Y j⟫ ^ 2 = f i j + f j i + (if i = j then 1 else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [f,h,h.not_gt,h.ne]
    · rw [real_inner_self_eq_norm_sq,u]
      simp [f]
    · simp [f,h,h.not_gt,h.ne',real_inner_comm (Y i) (Y j)]
  rw [e]
  simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_comm (f := fun j i => f i j)]
  norm_num
  ring

lemma transfer (eq : shape X = shape Y) (u : UnitPoints X) (cap : MaxLe X q) :
    UnitPoints Y ∧ MaxLe Y q ∧ moment Y 2 = moment X 2 := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff _ _).mp eq.symm
  have uy : UnitPoints Y := by intro i; rw [h,Q.norm_map,u]
  refine ⟨uy,?_,?_⟩
  · intro i j lt
    rw [h,h,Q.inner_map_map]
    rcases lt_or_gt_of_ne (σ.injective.ne lt.ne) with h₁|h₁
    · exact cap _ _ h₁
    · rw [real_inner_comm]
      exact cap _ _ h₁
  · have e : 2 * moment Y 2 + 8 = 2 * moment X 2 + 8 := by
      rw [full_moment uy,full_moment u,← Equiv.sum_comp σ (fun i => ∑ j, ⟪X i,X j⟫^2)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Equiv.sum_comp σ (fun j => ⟪X (σ i),X j⟫^2)]
      simp only [h,Q.inner_map_map]
    linarith

private lemma reorder (f : Fin 8 → Fin 8 → Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  simp_rw [Finset.sum_comm (f := fun j a => ∑ b, f _ j a b)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [Finset.sum_comm (f := fun j b => f _ j a b)]
  rw [Finset.sum_comm]

private lemma full_frame (Y : Points 8) :
    (∑ i, ∑ j, ⟪Y i,Y j⟫^2) = ∑ a, ∑ b, (∑ i, Y i a * Y i b)^2 := by
  let f (i j : Fin 8) (a b : Fin 3) := Y i a * Y i b * (Y j a * Y j b)
  have e (i j : Fin 8) : ⟪Y i,Y j⟫^2 = ∑ a, ∑ b, f i j a b := by
    rw [PiLp.inner_apply,sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [f,RCLike.inner_apply,conj_trivial]
    ring
  simp only [e]
  rw [reorder f]
  simp only [f,← Finset.mul_sum,← Finset.sum_mul,sq]

private lemma diag_bound (u : UnitPoints Y) :
    ∑ a, ((∑ i, Y i a ^ 2) - 8/3)^2 ≤ 2 * (moment Y 2 - 20/3) := by
  let g (a : Fin 3) := ∑ i, Y i a ^ 2
  have tr : ∑ a, g a = 8 := by
    have sq (i : Fin 8) : ∑ a, (Y i a)^2 = 1 := by
      simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
        using (show ‖Y i‖^2 = 1 from by rw [u i,one_pow])
    unfold g
    rw [Finset.sum_comm]
    norm_num [sq]
  have hb : ∑ a, g a ^ 2 ≤ 2 * moment Y 2 + 8 := by
    rw [full_moment u,full_frame]
    apply Finset.sum_le_sum
    intro a _
    simpa only [g,sq] using Finset.single_le_sum
      (f := fun b => (∑ i, Y i a * Y i b)^2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  change ∑ a, (g a - 8/3)^2 ≤ _
  rw [Fin.sum_univ_three] at tr hb ⊢
  nlinarith only [tr,hb]

lemma radius_point (A : Vec 3) (a : Fin 3) : A a ^ 2 ≤ radius A :=
  Finset.single_le_sum (f := fun i => A i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- Keep only the diagonal squares. Their perturbation contributes at
most a multiple of ε times the squared distance to the projection. -/
lemma radial_bound (u : UnitPoints Y) (h : Regular Y) {ε : ℝ} (he : 0 < ε)
    (ha : radius (scaledA ε Y) ≤ 7) :
    16 * ε^2 * radius (scaledA ε Y) ≤
    2 * (moment Y 2 - 20/3) + 2304 * ε * offset Y ^ 2 := by
  let g (a : Fin 3) := (∑ i, Y i a ^ 2) - 8/3
  have each (a) :
      16 * ε^2 * (scaledA ε Y a)^2 ≤ (g a)^2 + 768 * ε * offset Y ^ 2 := by
    let A := scaledA ε Y a
    have a3 : |A| ≤ 3 := by
      have le : A ^ 2 ≤ 7 := (radius_point _ a).trans ha
      nlinarith [sq_abs A]
    have d : |g a - 4 * (ε * A)| ≤ 32 * offset Y ^ 2 := by
      rw [← show cubeA Y a = ε * A from cubeA_val Y he a]
      exact diagonal u h a
    have small : |A * (g a - 4 * (ε * A))| ≤ 3 * (32 * offset Y ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul a3 d (abs_nonneg _) (by norm_num)
    have hlow := mul_le_mul_of_nonneg_left (abs_le.mp small).1 he.le
    change 16 * ε^2 * A^2 ≤ _
    nlinarith only [hlow,sq_nonneg (g a - 4 * (ε * A))]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at sum
  have hb : ∑ a, g a ^ 2 ≤ 2 * (moment Y 2 - 20/3) := diag_bound u
  unfold radius
  norm_num at sum
  linarith only [sum,hb]

end Sphere.Proofs.M575Work
