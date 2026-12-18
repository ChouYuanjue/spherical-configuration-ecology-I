import SphereWork.M580.Contacts
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs.M580Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

theorem coordSign_isSign (h : SignGroup) (i : Fin 3) : Sign (coordSign h i) := by
  fin_cases h <;> fin_cases i <;> norm_num [Sign,coordSign,chi]

theorem negCoordSign_isSign (h : SignGroup) (i : Fin 3) : Sign (-coordSign h i) := by
  fin_cases h <;> fin_cases i <;> norm_num [Sign,coordSign,chi]

theorem evenSigns_complete (ε : Profile) (h : ∀ i, Sign (ε i)) (he : (∏ i, ε i) = 1) :
    ∃ g : SignGroup, ε = coordSign g := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Sign] at h0 h1 h2
  rw [Fin.prod_univ_three] at he
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · refine ⟨0,?_⟩
    funext i
    fin_cases i <;> simp [h0,h1,h2,coordSign,chi]
  · norm_num [h0,h1,h2] at he
  · norm_num [h0,h1,h2] at he
  · refine ⟨1,?_⟩
    funext i
    fin_cases i <;> simp [h0,h1,h2,coordSign,chi]
  · norm_num [h0,h1,h2] at he
  · refine ⟨2,?_⟩
    funext i
    fin_cases i <;> simp [h0,h1,h2,coordSign,chi]
  · refine ⟨3,?_⟩
    funext i
    fin_cases i <;> simp [h0,h1,h2,coordSign,chi]
  · norm_num [h0,h1,h2] at he

theorem oddSigns_complete (ε : Profile) (h : ∀ i, Sign (ε i)) (he : (∏ i, ε i) = -1) :
    ∃ g : SignGroup, ε = fun i => -coordSign g i := by
  let θ : Profile := fun i => -ε i
  have ht (i : Fin 3) : Sign (θ i) := by
    rcases h i with h1|h1 <;> simp [θ,h1,Sign]
  have hp : (∏ i : Fin 3, θ i) = 1 := by
    rw [Fin.prod_univ_three] at he ⊢
    change (-ε 0)*(-ε 1)*(-ε 2) = 1
    linear_combination -he
  obtain ⟨g, hg⟩ := evenSigns_complete θ ht hp
  refine ⟨g,?_⟩
  funext i
  have e := congrFun hg i
  change -ε i = coordSign g i at e
  linarith

theorem canonical_range (u v x y : Profile)
    (hu : ∀ i, u i = Real.sqrt (x i)) (hv : ∀ i, v i = Real.sqrt (y i)) :
    Set.range (canonicalPoints u v) = signedGroup x 1 ∪ signedGroup y (-1) := by
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    rcases index_dichotomy i with ⟨g,rfl⟩|⟨g,rfl⟩
    · left
      refine ⟨coordSign g, coordSign_isSign g, ?_, ?_⟩
      · rwa [Fin.prod_univ_three,coordSign_prod]
      · intro j
        rw [canonical_top,physicalPoint_apply,hu j]
    · right
      refine ⟨fun j => -coordSign g j, negCoordSign_isSign g, ?_, ?_⟩
      · rw [Fin.prod_univ_three]
        linear_combination -(coordSign_prod g)
      · intro j
        rw [canonical_bot]
        change -(coordSign g j*v j) = _
        rw [hv j]
        ring
  · rintro (⟨ε,hε,hp,hpoint⟩|⟨ε,hε,hp,hpoint⟩)
    · obtain ⟨g,rfl⟩ := evenSigns_complete ε hε hp
      refine ⟨topIndex g,?_⟩
      rw [canonical_top]
      apply PiLp.ext
      intro j
      rw [physicalPoint_apply,hu j,hpoint]
    · obtain ⟨g,rfl⟩ := oddSigns_complete ε hε hp
      refine ⟨botIndex g,?_⟩
      rw [canonical_bot]
      apply PiLp.ext
      intro j
      change -(coordSign g j*v j) = w j
      rw [hv j,hpoint]
      ring

end

end Sphere.Proofs.M580Work
