import SphereWork.M866.Move
import Mathlib.Logic.Equiv.Fintype

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

def standard (X : P) (b : Bool) : Prop :=
  if b then ⟪X 0,X 1⟫ = ⟪X 0,X 2⟫ else ⟪X 0,X 1⟫ = ⟪X 2,X 3⟫

lemma standard_repeat {X : P} {b : Bool} (h : standard X b) :
    (repeatedEdges X).Nonempty := by
  refine ⟨⟨(0,1),by decide⟩,?_⟩
  cases b
  · exact ⟨⟨(2,3),by decide⟩,by decide,h⟩
  · exact ⟨⟨(0,2),by decide⟩,by decide,h⟩

private lemma common {X : P} (a b c : Fin 7) (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : b ≠ c) (he : ⟪X a,X b⟫ = ⟪X a,X c⟫) :
    ∃ σ : Perm, ∃ b : Bool, standard (X ∘ σ) b := by
  let Y : Fin 3 → Fin 7 := ![a,b,c]
  have hi : Function.Injective Y := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Y,h1,h2,h3,h1.symm,h2.symm,h3.symm]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE (by decide : 3 ≤ 7)) Y (Fin.castLE_injective _) hi
  have h0 : σ 0 = a := hσ 0
  have h1 : σ 1 = b := hσ 1
  have h2 : σ 2 = c := hσ 2
  exact ⟨σ,true,by simpa [standard,h0,h1,h2] using he⟩

theorem relabel {X : P} (h : (repeatedEdges X).Nonempty) :
    ∃ σ : Perm, ∃ b : Bool, standard (X ∘ σ) b := by
  obtain ⟨⟨⟨a,b⟩,hab⟩,⟨⟨c,d⟩,hcd⟩,hne,he⟩ := h
  change a < b at hab
  change c < d at hcd
  change ⟪X a,X b⟫ = ⟪X c,X d⟫ at he
  have hn : a ≠ c ∨ b ≠ d := by
    by_contra! bad
    exact hne (Subtype.ext (Prod.ext bad.1 bad.2))
  by_cases ac : a = c
  · subst c
    exact common a b d hab.ne hcd.ne (hn.resolve_left (not_not.mpr rfl)) he
  by_cases ad : a = d
  · subst d
    rw [real_inner_comm (X a) (X c)] at he
    exact common a b c hab.ne ac (by omega) he
  by_cases bc : b = c
  · subst c
    rw [real_inner_comm (X b) (X a)] at he
    exact common b a d hab.ne' hcd.ne ad he
  by_cases bd : b = d
  · subst d
    rw [real_inner_comm (X b) (X a),real_inner_comm (X b) (X c)] at he
    exact common b a c hab.ne' hcd.ne' ac he
  let Y : Fin 4 → Fin 7 := ![a,b,c,d]
  have hi : Function.Injective Y := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Y] <;> omega
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE (by decide : 4 ≤ 7)) Y (Fin.castLE_injective _) hi
  have h0 : σ 0 = a := hσ 0
  have h1 : σ 1 = b := hσ 1
  have h2 : σ 2 = c := hσ 2
  have h3 : σ 3 = d := hσ 3
  exact ⟨σ,false,by simpa [standard,h0,h1,h2,h3] using he⟩

end Sphere.Proofs.M866Work
