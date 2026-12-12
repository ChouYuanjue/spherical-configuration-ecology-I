import SphereStatements

/-! Checks of the quantifiers and of independence from the choice of representative. -/
noncomputable section
open MeasureTheory
namespace Sphere
variable {n : ℕ} {X Y : Points n}

private theorem double_energy (K : E → E → ℝ) (sym : ∀ x y, K x y = K y x)
    (X : Points n) :
    Energy K X + Energy K X = ∑ i : Fin n, ∑ j : Fin n,
      if i = j then 0 else K (X i) (X j) := by
  have alt : Energy K X = ∑ i : Fin n, ∑ j : Fin n,
      if j < i then K (X i) (X j) else 0 := by
    simp only [Energy, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [sym (X j) (X i)]
  conv => lhs; rhs; rw [alt]
  simp only [Energy, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp
  · simp [h, h.ne', not_lt.mpr h.le]

theorem energy_eq_of_shape_eq (K : E → E → ℝ) (sym : ∀ x y, K x y = K y x)
    (inv : ∀ (Q : O) x y, K (Q x) (Q y) = K x y) (he : shape X = shape Y) :
    Energy K X = Energy K Y := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff X Y).mp he
  let F := fun i j : Fin n => if i = j then (0 : ℝ) else K (Y i) (Y j)
  have eq : Energy K X + Energy K X = Energy K Y + Energy K Y := by
    rw [double_energy K sym, double_energy K sym]
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, F (σ i) (σ j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [F, Equiv.apply_eq_iff_eq, h, inv]
      _ = ∑ i : Fin n, ∑ j : Fin n, F (σ i) j :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (F (σ i))
      _ = _ := Equiv.sum_comp σ (fun i => ∑ j : Fin n, F i j)
  rw [← two_mul, ← two_mul] at eq
  exact mul_left_cancel₀ two_ne_zero eq

theorem realizable_of_shape_eq (hx : Configuration X) (he : shape X = shape Y)
    (hy : Realizable Y) : Realizable X := by
  obtain ⟨V, hv, _, hm⟩ := hy
  refine ⟨V, hv, hx, ?_⟩
  intro Z hz
  have h := energy_eq_of_shape_eq (chord V)
    (fun x y => by simp only [chord, norm_sub_rev x y])
    (fun Q x y => by simp only [chord, ← map_sub, Q.norm_map]) he
  exact h.le.trans (hm Z hz)

theorem finite_of_shape_eq (hx : Configuration X) (he : shape X = shape Y)
    (hy : FiniteRealizable Y) : FiniteRealizable X := by
  obtain ⟨k,hk,w,lam,hw,hl,_,hm⟩ := hy
  refine ⟨k,hk,w,lam,hw,hl,hx,?_⟩
  intro Z hz
  let f := fun t => ∑ j, w j * Real.exp (lam j * t)
  have h := energy_eq_of_shape_eq (dot f)
    (fun x y => by unfold dot; rw [real_inner_comm])
    (fun Q x y => by unfold dot; rw [Q.inner_map_map]) he
  exact h.le.trans (hm Z hz)

theorem occurs_iff_inter (n : ℕ) (G : Set (E → E)) (L : List ℕ) :
    Occurs n G L ↔
      (Shapes (fun X : Points n => HasType X G L) ∩ Shapes Realizable).Nonempty := by
  constructor
  · rintro ⟨X,ht,hr⟩
    have hx := hr.choose_spec.2.1
    exact ⟨shape X, ⟨X,hx,ht,rfl⟩, X,hx,hr,rfl⟩
  · rintro ⟨_, ⟨X,hx,ht,hp⟩, Y,_,hy,hq⟩
    exact ⟨X,ht,realizable_of_shape_eq hx (hp.symm.trans hq) hy⟩

theorem row_iff_subset (n : ℕ) (G : Set (E → E)) (L : List ℕ) (d : ℕ) :
    Row n G L d ↔
      let T := Shapes (fun X : Points n => HasType X G L)
      dimH T ≤ d ∧ ∃ U : Set (ShapeSpace n), IsOpen U ∧ (U ∩ T).Nonempty ∧
        U ∩ T ⊆ Shapes FiniteRealizable ∧ dimH (U ∩ T) = d := by
  constructor
  · rintro ⟨h,U,ho,hn,hd,hs⟩
    refine ⟨h,U,ho,hn,?_,hd⟩
    rintro p ⟨hp,X,hx,ht,hX⟩
    exact ⟨X,hx,hs X hx ht (hX ▸ hp),hX⟩
  · rintro ⟨h,U,ho,hn,hs,hd⟩
    refine ⟨h,U,ho,hn,hd,?_⟩
    intro X hx ht hp
    obtain ⟨Y,_,hy,he⟩ := hs ⟨hp,X,hx,ht,rfl⟩
    exact finite_of_shape_eq hx he hy

/-- Full trivial symmetry means exactly the C1 row of n singleton orbits. -/
theorem trivial_iff_type (hx : Configuration X) :
    Trivial X ↔ HasType X C1 (List.replicate n 1) := by
  constructor
  · intro ht
    refine ⟨⟨LinearIsometryEquiv.refl ℝ E, ht⟩, ?_⟩
    have ho (p : E) : orbit (FullGroup X) p = {p} := by
      ext y
      change FullGroup X = {id} at ht
      simp [orbit, ht, eq_comm]
    let e : Fin (List.replicate n (1 : ℕ)).length ≃ Fin n := finCongr (by simp)
    refine ⟨fun i => X (e i), ?_, ?_⟩
    · intro i
      exact ⟨⟨e i, rfl⟩, by simp [ho]⟩
    · rintro _ ⟨i,rfl⟩
      refine ⟨e.symm i, by simp [ho], ?_⟩
      intro j hj
      rw [ho, Set.mem_singleton_iff] at hj
      exact e.injective ((hx.1 hj).symm.trans (e.apply_symm_apply i).symm)
  · rintro ⟨⟨Q,hQ⟩,_⟩
    unfold Trivial
    ext g
    constructor
    · rintro ⟨⟨A,rfl⟩,hp⟩
      let B := (Q.symm.trans A).trans Q
      have hb : (B : E → E) ∈ FullGroup (fun i => Q (X i)) := by
        refine ⟨⟨B,rfl⟩,?_⟩
        unfold Preserves at hp ⊢
        have he := congrArg (fun s : Set E => Q '' s) hp
        simpa [← Set.range_comp, Function.comp_def, B] using he
      rw [hQ] at hb
      change (B : E → E) = id at hb
      change (A : E → E) = id
      funext x
      apply Q.injective
      simpa [B] using congrFun hb (Q x)
    · rintro (rfl : g = id)
      exact ⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩, Set.image_id _⟩

theorem no_trivial_eight_iff :
    NoTrivialEight ↔ ¬ Occurs 8 C1 [1,1,1,1,1,1,1,1] := by
  constructor
  · rintro h ⟨X,ht,hr⟩
    exact h X hr ((trivial_iff_type hr.choose_spec.2.1).mpr ht)
  · intro h X hr ht
    exact h ⟨X, (trivial_iff_type hr.choose_spec.2.1).mp ht, hr⟩

#print axioms Sphere.no_trivial_eight_iff
#print axioms Sphere.row_iff_subset
#print axioms Sphere.occurs_iff_inter
end Sphere
