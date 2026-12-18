import SphereWork.M581.OrbitGeometry

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

theorem cubeSign_isSign (i : Fin 8) (k : Fin 3) : Sign (cubeSigns i k) := by
  fin_cases i <;> fin_cases k <;> norm_num [Sign,cubeSigns]

theorem cubeSign_layer (i : Fin 8) :
    (∏ k : Fin 3, cubeSigns i k) = if i.val < 4 then 1 else -1 := by
  fin_cases i <;> norm_num [Fin.prod_univ_three,cubeSigns]

private theorem cubeSign_complete (u : Fin 3 → ℝ) (hu : ∀ k, Sign (u k)) :
    ∃ i : Fin 8, u = cubeSigns i := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  change u 0=1 ∨ u 0= -1 at h0
  change u 1=1 ∨ u 1= -1 at h1
  change u 2=1 ∨ u 2= -1 at h2
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · refine ⟨0,?_⟩
    funext k
    fin_cases k <;> norm_num [cubeSigns,h0,h1,h2]
  · refine ⟨7,?_⟩
    funext k
    fin_cases k <;> norm_num [cubeSigns,h0,h1,h2]
  · refine ⟨6,?_⟩
    funext k
    fin_cases k <;> norm_num [cubeSigns,h0,h1,h2]
  · refine ⟨1,?_⟩
    funext k
    fin_cases k <;> norm_num [cubeSigns,h0,h1,h2]
  · refine ⟨5,?_⟩
    funext k
    fin_cases k <;> norm_num [cubeSigns,h0,h1,h2]
  · refine ⟨2,?_⟩
    funext k
    fin_cases k <;> norm_num [cubeSigns,h0,h1,h2]
  · refine ⟨3,?_⟩
    funext k
    fin_cases k <;> norm_num [cubeSigns,h0,h1,h2]
  · refine ⟨4,?_⟩
    funext k
    fin_cases k <;> norm_num [cubeSigns,h0,h1,h2]

def profileSq (x : ℝ) : Fin 3 → ℝ := ![flatSq x,flatSq x,x]

theorem orbit_range (x y : ℝ) :
    Set.range (orbitPoints x y) = signedGroup (profileSq x) 1 ∪ signedGroup (profileSq y) (-1) := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i.val < 4
    · left
      refine ⟨cubeSigns i,cubeSign_isSign i,by rw [cubeSign_layer,ite_eq_left hi],?_⟩
      intro k
      rw [orbitPoints_apply,orbitHeight,ite_eq_left hi]
      fin_cases k <;> rfl
    · right
      refine ⟨cubeSigns i,cubeSign_isSign i,by rw [cubeSign_layer,ite_eq_right hi],?_⟩
      intro k
      rw [orbitPoints_apply,orbitHeight,ite_eq_right hi]
      fin_cases k <;> rfl
  · rintro (⟨sign,hSign,hp,hs⟩|⟨sign,hSign,hp,hs⟩)
    · obtain ⟨i,rfl⟩ := cubeSign_complete sign hSign
      rw [cubeSign_layer] at hp
      have hi : i.val < 4 := by
        by_contra! ht
        rw [ite_eq_right (by omega : ¬ i.val < 4)] at hp
        norm_num at hp
      refine ⟨i,?_⟩
      apply PiLp.ext
      intro k
      rw [hs,orbitPoints_apply,orbitHeight,ite_eq_left hi]
      fin_cases k <;> rfl
    · obtain ⟨i,rfl⟩ := cubeSign_complete sign hSign
      rw [cubeSign_layer] at hp
      have hi : ¬ i.val < 4 := by
        intro hi
        rw [ite_eq_left hi] at hp
        norm_num at hp
      refine ⟨i,?_⟩
      apply PiLp.ext
      intro k
      rw [hs,orbitPoints_apply,orbitHeight,ite_eq_right hi]
      fin_cases k <;> rfl

theorem align_AsZ {X : Points 8} {q : ℝ} (hlo : (8:ℝ)/25 < q) (hhi : q < 1/3)
    (hX : AsZ X q) : ∃ x y : ℝ, ShapeRoots q x y ∧ ∃ (Q : O) (σ : Equiv.Perm (Fin 8)),
      ∀ i, Q (X i) = orbitPoints x y (σ i) := by
  classical
  obtain ⟨Q,a,b,hab,hb,hm,hs,hS⟩ := hX
  let x := a^2
  let y := b^2
  have ha : 0 < a := hb.trans_le hab
  have hroot : ShapeRoots q x y := by
    refine ⟨hlo,hhi,by dsimp [x]; positivity,by dsimp [y]; positivity,?_,hs,?_⟩
    · dsimp [x,y]
      exact pow_le_pow_left₀ hb.le hab 2
    · dsimp [x,y]
      rw [← mul_pow,hm]
  have he : Set.range (fun i => Q (X i)) = Set.range (orbitPoints x y) := by
    rw [hS,orbit_range]
    rfl
  have witness (i : Fin 8) : ∃ j : Fin 8, Q (X j) = orbitPoints x y i := by
    have hm' : orbitPoints x y i ∈ Set.range (orbitPoints x y) := ⟨i,rfl⟩
    rwa [← he] at hm'
  choose k hk using witness
  have hi : Function.Injective k := by
    intro i j h
    apply (orbit_configuration hroot).1
    rw [← hk i,← hk j,h]
  let e := Equiv.ofBijective k ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨x,y,hroot,Q,e.symm,?_⟩
  intro i
  have hh := hk (e.symm i)
  have heq : k (e.symm i) = i := e.apply_symm_apply i
  rwa [heq] at hh

end
end Sphere.Proofs.M581Work
