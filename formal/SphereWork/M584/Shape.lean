import SphereWork.M584.Move
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {X Y : Points 8} {q : ℝ}

/-- The two orbits must account for eight distinct points even when
the description of the signed sets is used without an injectivity clause. -/
lemma two_orbits_injective (hx : HasType X D2d [4,4]) : Function.Injective X := by
  obtain ⟨p,hp,part⟩ := hx.2
  let A (i : Fin 2) := orbit (FullGroup X) (p i)
  have sub (i) : A i ⊆ range X := by
    rintro x ⟨g,⟨_,hg⟩,rfl⟩
    rw [← show g '' range X = range X from hg]
    exact mem_image_of_mem _ (hp i).1
  have dis : Disjoint (A 0) (A 1) := by
    apply disjoint_left.mpr
    intro x h0 h1
    exact (show (0 : Fin 2) ≠ 1 by decide) ((part x (sub 0 h0)).unique h0 h1)
  have card : (A 0 ∪ A 1).ncard = 8 := by
    rw [ncard_union_eq dis ((finite_range X).subset (sub 0)) ((finite_range X).subset (sub 1)),
      show (A 0).ncard = 4 from (hp 0).2,show (A 1).ncard = 4 from (hp 1).2]
  have le := ncard_le_ncard (union_subset (sub 0) (sub 1)) (finite_range X)
  have eq : (X '' univ).ncard = (univ : Set (Fin 8)).ncard := by
    refine le_antisymm (ncard_image_le (f := X) finite_univ) ?_
    rw [image_univ,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
    exact card.symm.trans_le le
  exact injOn_univ.mp (injOn_of_ncard_image_eq eq)

private lemma same_roots {a b c d : ℝ} (ba : b ≤ a) (bp : 0 < b)
    (ab : a*b = q) (asq : a^2+b^2 = 1-3*q^2)
    (dc : d ≤ c) (dp : 0 < d) (cd : c*d = q) (csq : c^2+d^2 = 1-3*q^2) :
    a = c ∧ b = d := by
  have add : a+b = c+d := (sq_eq_sq₀ (by linarith) (by linarith)).mp (by nlinarith)
  have sub : a-b = c-d := (sq_eq_sq₀ (by linarith) (by linarith)).mp (by nlinarith)
  constructor <;> linarith

lemma same_shape (x : AsZ X q) (y : AsZ Y q) (hx : HasType X D2d [4,4]) :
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
    exact two_orbits_injective hx (Q.injective (by rw [← hσ,h,hσ]))
  let π := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨inj,rfl⟩)
  refine (shape_eq_iff X Y).mpr ⟨R.trans Q.symm,π,fun i => ?_⟩
  change X i = Q.symm (R (Y (σ i)))
  rw [hσ,Q.symm_apply_apply]

/-- The quarter-turn with the vertical sign reversed fixes no nonzero sum. -/
lemma centered_of_type (cx : Configuration X) (hx : HasType X D2d [4,4]) :
    Centered X := by
  obtain ⟨R,e⟩ := hx.1
  let Y := fun i => R (X i)
  have m : turn (Real.pi/2) 1 (-1) ∈ FullGroup Y := by
    change turn (Real.pi/2) 1 (-1) ∈ FullGroup (fun i => R (X i))
    rw [e]
    exact ⟨1,1,Or.inl rfl,by norm_num⟩
  obtain ⟨⟨U,hU⟩,h⟩ := m
  rw [← hU] at h
  have ex (i) : ∃ j, Y j = U (Y i) := by
    change U (Y i) ∈ range Y
    rw [← show U '' range Y = range Y from h]
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  choose σ hσ using ex
  have inj : Function.Injective σ := by
    intro i j h
    have yi : Function.Injective Y := R.injective.comp cx.1
    exact yi (U.injective (by rw [← hσ,h,hσ]))
  let π := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨inj,rfl⟩)
  let S := ∑ i, Y i
  have fix : turn (Real.pi/2) 1 (-1) S = S := by
    rw [← hU]
    change U (∑ i, Y i) = ∑ i, Y i
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun i _ => (hσ i).symm)).trans (Equiv.sum_comp π Y)
  have z : S = 0 := by
    have a := congrArg (fun p : E => p 0) fix
    have b := congrArg (fun p : E => p 1) fix
    have c := congrArg (fun p : E => p 2) fix
    simp [turn,xyz] at a b c
    ext i
    fin_cases i <;> simp <;> linarith
  unfold Centered
  apply R.injective
  rw [map_sum,map_zero]
  exact z

end Sphere.Proofs.M584Work
