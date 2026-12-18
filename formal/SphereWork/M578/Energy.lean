/- The ordered pair sum and relabeling argument are adapted from
   SphereWork/M506/Move.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0.
   The ordered roots and matching argument are adapted from
   SphereWork/M584/Shape.lean by @inertia42,
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0.
   Here the configuration hypothesis supplies injectivity directly. -/
import SphereTasks.Part5

noncomputable section
namespace Sphere.Proofs.M578Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

section
variable {n : ℕ} {X Y : Points n}

private lemma doubled (f : ℝ → ℝ) (X : Points n) :
    Energy (dot f) X + Energy (dot f) X =
      ∑ i, ∑ j, if i = j then 0 else f ⟪X i,X j⟫ := by
  let e (i j : Fin n) := if i < j then f ⟪X i,X j⟫ else 0
  have h : Energy (dot f) X = ∑ i, ∑ j, e i j := by
    simp only [Energy,dot,e,Finset.sum_filter]
  have he (i j : Fin n) : (if i = j then 0 else f ⟪X i,X j⟫) = e i j + e j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [e,h,h.ne,h.not_gt]
    · simp [h,e]
    · simp [e,h,h.ne',h.not_gt,real_inner_comm (X i) (X j)]
  simp only [h,he,Finset.sum_add_distrib]
  exact congrArg ((∑ i, ∑ j, e i j) + ·) Finset.sum_comm

lemma energy_move (f : ℝ → ℝ) (Q : O) (σ : Equiv.Perm (Fin n))
    (e : ∀ i, Y i = Q (X (σ i))) : Energy (dot f) Y = Energy (dot f) X := by
  have h : Energy (dot f) Y + Energy (dot f) Y = Energy (dot f) X + Energy (dot f) X := by
    rw [doubled,doubled,← Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else f ⟪X i,X j⟫)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else f ⟪X (σ i),X j⟫)]
    simp only [e,Q.inner_map_map,EmbeddingLike.apply_eq_iff_eq]
  linarith

lemma energy_shape (f : ℝ → ℝ) (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,e⟩ := (shape_eq_iff _ _).mp h
  exact energy_move _ Q σ e

end

private lemma same_roots {a b c d : ℝ} (ba : b ≤ a) (bp : 0 < b)
    (ab : a*b = q) (asq : a^2+b^2 = 1-3*q^2)
    (dc : d ≤ c) (dp : 0 < d) (cd : c*d = q) (csq : c^2+d^2 = 1-3*q^2) :
    a = c ∧ b = d := by
  have add : a+b = c+d := (sq_eq_sq₀ (by linarith) (by linarith)).mp (by nlinarith)
  have sub : a-b = c-d := (sq_eq_sq₀ (by linarith) (by linarith)).mp (by nlinarith)
  constructor <;> linarith

lemma same_shape (x : AsZ X q) (y : AsZ Y q) (hx : Configuration X) :
    shape X = shape Y := by
  obtain ⟨Q,a,b,ba,bp,ab,asq,e⟩ := x
  obtain ⟨R,c,d,dc,dp,cd,csq,e'⟩ := y
  obtain ⟨rfl,rfl⟩ := same_roots ba bp ab asq dc dp cd csq
  have eq : range (fun i => Q (X i)) = range (fun i => R (Y i)) := e.trans e'.symm
  have ex (i) : ∃ j, R (Y j) = Q (X i) := by
    change Q (X i) ∈ range (fun j => R (Y j))
    rw [← eq]
    exact ⟨i,rfl⟩
  choose σ hσ using ex
  have inj : Function.Injective σ := by
    intro i j h
    exact hx.1 (Q.injective (by rw [← hσ,h,hσ]))
  let π := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨inj,rfl⟩)
  refine (shape_eq_iff X Y).mpr ⟨R.trans Q.symm,π,fun i => ?_⟩
  change X i = Q.symm (R (Y (σ i)))
  rw [hσ,Q.symm_apply_apply]

lemma asZ_of_shape (h : shape X = shape Y) (y : AsZ Y q) : AsZ X q := by
  obtain ⟨Q,σ,e⟩ := (shape_eq_iff _ _).mp h
  obtain ⟨R,a,b,ba,bp,ab,asq,eq⟩ := y
  refine ⟨Q.symm.trans R,a,b,ba,bp,ab,asq,?_⟩
  rw [← eq]
  change range (fun i => R (Q.symm (X i))) = _
  simp only [e,Q.symm_apply_apply]
  exact σ.surjective.range_comp (fun i => R (Y i))

lemma unit_of_shape (h : shape X = shape Y) (u : UnitPoints X) : UnitPoints Y := by
  obtain ⟨Q,σ,e⟩ := (shape_eq_iff _ _).mp h.symm
  intro i
  rw [e,Q.norm_map,u]

end Sphere.Proofs.M578Work
