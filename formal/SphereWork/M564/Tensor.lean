import SphereWork.M564.Move
import SphereTasks.Part4

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

abbrev Slot (r : ℕ) := Fin r → Fin 3

def components (X : Points 8) (r : ℕ) (a : Slot r) : ℝ :=
  ∑ i : Fin 8, ∏ j, X i (a j)

def cub (X : Points 8) (i : Fin (Fintype.card (Slot 3))) :=
  components X 3 ((Fintype.equivFin _).symm i)

def mu (X : Points 8) (a : Fin 3) : ℝ := ∑ i, X i a

def quad (X : Points 8) (a b : Fin 3) : ℝ := ∑ i, X i a * X i b

lemma inner_sum (x y : E) : ⟪x,y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial,mul_comm]

lemma quad_symm (X) (a b) : quad X a b = quad X b a := by
  simp only [quad,mul_comm]

lemma trace_quad {X : Points 8} (u : UnitPoints X) :
    quad X 0 0 + quad X 1 1 + quad X 2 2 = 8 := by
  have h (i) : ∑ a, X i a * X i a = 1 := by
    rw [← inner_sum,real_inner_self_eq_norm_sq,u,one_pow]
  have s := congrArg (fun f : Fin 8 → ℝ => ∑ i, f i) (funext h)
  simpa only [Fin.sum_univ_three,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one,quad] using s

lemma comp₁ (X : Points 8) (a : Slot 1) : components X 1 a = mu X (a 0) := by
  simp [components,mu]

lemma comp₂ (X : Points 8) (a : Slot 2) : components X 2 a = quad X (a 0) (a 1) := by
  simp only [components,Fin.prod_univ_two,quad]

private lemma inner_pow (r : ℕ) (x y : E) :
    ⟪x,y⟫^r = ∑ a : Slot r, (∏ k, x (a k)) * (∏ k, y (a k)) := by
  have h := Fintype.prod_sum (fun (_ : Fin r) (i : Fin 3) => x i * y i)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_mul_distrib,inner_sum] using h

lemma moment_decomp {X : Points 8} (u : UnitPoints X) (r : ℕ) :
    ∑ a : Slot r, (components X r a)^2 = 8 + 2 * moment X r := by
  calc
    _ = ∑ i, ∑ j, ⟪X i,X j⟫^r := by
      simp only [components,sq,Finset.sum_mul_sum,inner_pow]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      have h (i j : Fin 8) : ⟪X i,X j⟫^r =
          (if i = j then (1:ℝ) else 0) + (if i = j then 0 else ⟪X i,X j⟫^r) := by
        by_cases e : i = j
        · subst j; simp [u i]
        · simp [e]
      have e := doubled (fun t => t^r) X
      rw [moment,two_mul,e]
      have a : (∑ i, ∑ j, ⟪X i,X j⟫^r) =
          ∑ i, ∑ j, ((if i = j then (1:ℝ) else 0) + (if i = j then 0 else ⟪X i,X j⟫^r)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
      rw [a]
      simp [Finset.sum_add_distrib]

lemma first_sq {X : Points 8} (u : UnitPoints X) :
    ∑ a, (mu X a)^2 = 8 + 2 * moment X 1 := by
  let e : Slot 1 ≃ Fin 3 :=
    ⟨fun a => a 0,fun a _ => a,fun f => funext fun i => congrArg f (Subsingleton.elim _ _),fun _ => rfl⟩
  rw [← moment_decomp u,← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun a _ => by rw [comp₁]; rfl

lemma second_sq {X : Points 8} (u : UnitPoints X) :
    ∑ a, ∑ b, (quad X a b)^2 = 8 + 2 * moment X 2 := by
  let e : Slot 2 ≃ Fin 3 × Fin 3 :=
    ⟨fun a => (a 0,a 1),fun a => ![a.1,a.2],fun f => by funext i; fin_cases i <;> rfl,fun _ => rfl⟩
  rw [← moment_decomp u]
  have h := Equiv.sum_comp e (fun a => (quad X a.1 a.2)^2)
  rw [Fintype.sum_prod_type] at h
  exact h.symm.trans (Finset.sum_congr rfl fun a _ => by rw [comp₂]; rfl)

lemma third_sq {X : Points 8} (u : UnitPoints X) :
    ∑ a, (cub X a)^2 = 8 + 2 * moment X 3 := by
  rw [← moment_decomp u]
  exact Equiv.sum_comp (Fintype.equivFin _).symm (fun a => (components X 3 a)^2)

lemma component_smooth (i : Fin 8) (a : Fin 3) :
    ContDiff ℝ 2 (fun X : Points 8 => X i a) :=
  let p : E →L[ℝ] ℝ := EuclideanSpace.proj a
  p.contDiff.comp (show ContDiff ℝ 2 (fun X : Points 8 => X i) by fun_prop)

lemma component₁_smooth (a) : ContDiff ℝ 2 (fun X : Points 8 => mu X a) :=
  ContDiff.sum fun i _ => component_smooth i a

lemma component₂_smooth (a b) : ContDiff ℝ 2 (fun X : Points 8 => quad X a b) :=
  ContDiff.sum fun i _ => (component_smooth i a).mul (component_smooth i b)

lemma cub_reg : ContDiff ℝ 2 cub := by
  refine contDiff_pi.mpr fun i => ?_
  let a := (Fintype.equivFin (Slot 3)).symm i
  change ContDiff ℝ 2 (fun X => components X 3 a)
  simp only [components,Fin.prod_univ_three]
  exact ContDiff.sum fun i _ =>
    ((component_smooth i _).mul (component_smooth i _)).mul (component_smooth i _)

end Sphere.Proofs.M564Work
