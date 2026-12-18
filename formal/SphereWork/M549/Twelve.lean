import SphereWork.M549.Weight

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Only four adjacent contacts can occur. At the code, all twelve
candidate rows are independent by M534, so every actual active
subset retains full row rank nearby. -/
namespace Contact
open Lift

abbrev possible := Srows {1,2,5,6}
def independent (X : Points 8) := ∀ t : possible → ℝ,
  ∃ v, Tangent X v ∧ ∀ q : possible, edgeD X v q.1.1 q.1.2 = t q

lemma independence (h : M534) :
    ∀ᶠ X in 𝓝 optEight, UnitPoints X → independent X := by
  let s : Finset (Fin 8 × Fin 8) :=
    {(0,2),(1,3),(2,4),(3,5),(4,6),(5,7),(6,0),(7,1),(1,2),(2,3),(5,6),(6,7)}
  have e : ∀ p, p ∈ s ↔ p ∈ possible := by
    change ∀ p, p ∈ s ↔ p.2 = p.1+2 ∨ (p.1 ∈ ({1,2,5,6} : Set (Fin 8)) ∧ p.2 = p.1+1)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    unfold s
    decide
  let _ : Fintype possible := Fintype.ofFinset s e
  have ca : Fintype.card possible = 12 := by
    rw [Fintype.card_ofFinset]
    unfold s
    decide
  have a := surj_full (I := {1,2,5,6}) ca h.2.2.2.2.1
  exact rows_near (fun p : possible => p.1) a

lemma row_subset {X : Points 8} {M : ℝ} (a : independent X)
    (h : ∀ i j, i < j → ⟪X i,X j⟫ = M → (i,j) ∈ possible ∨ (j,i) ∈ possible) :
    RowFull X M := by
  classical
  let S := {p | p ∈ possible ∧ p.1 ≠ p.2 ∧ ⟪X p.1,X p.2⟫ = M}
  apply rowFull_of (S := S)
  · intro t
    let u : possible → ℝ := fun p => if e : p.1 ∈ S then t ⟨p.1,e⟩ else 0
    obtain ⟨v,b,r⟩ := a u
    refine ⟨v,b,?_⟩
    intro p
    simpa only [u,p.2,dite_true] using r ⟨p.1,p.2.1⟩
  · exact fun _ b => b.2
  · intro p v e
    rcases h _ _ v e with b|b
    · exact .inl ⟨b,v.ne,e⟩
    · exact .inr ⟨b,v.ne',(real_inner_comm _ _).trans e⟩

lemma nonzero_possible {β : Vec 8} {x y : ℝ} {i j : Fin 8} (h : coeff β x y i j ≠ 0) :
    (i,j) ∈ possible ∨ (j,i) ∈ possible := by
  have a (i j) (b : (i,j) ∉ possible) : orientedW β x y i j = 0 := by
    have u : j ≠ i+2 := fun e => b (Or.inl e)
    by_cases v : j = i+1
    · have w : i ∉ ({1,2,5,6} : Set (Fin 8)) := fun e => b (Or.inr ⟨e,v⟩)
      have n : adj x y i = 0 := by fin_cases i <;> simp [adj] at w ⊢
      simp [orientedW,u,n]
    · simp [orientedW,u,v]
  by_contra! n
  exact h (by rw [coeff,a i j n.1,a j i n.2,add_zero])

end Contact

end Sphere.Proofs.M549Work
