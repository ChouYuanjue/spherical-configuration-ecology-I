import SphereTasks.Part1TamBase

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
variable {n : ℕ} {q : ℝ}

private theorem hit {X : Points n} {t : ℝ} (le : MaxLe X t)
    (hn : ¬ MaxLt X t) : MaxEq X t := by
  refine ⟨le, ?_⟩
  by_contra no
  apply hn
  intro i j h
  exact lt_of_le_of_ne (le i j h) fun he => no ⟨i,j,h,he.symm⟩

private theorem reduce {T : Points n → Prop}
    (ha : Attain n q) (hm : Move n) (hc : Classify n q T)
    (X : Points n) (hx : Configuration X) (h : MaxLe X q) : MaxEq X q ∧ T X := by
  classical
  obtain ⟨t,ht,hq,⟨Y,hy,ey⟩,optimal⟩ := ha X hx h
  let P := fun k : ℕ => ∃ Z : Points n, Configuration Z ∧ MaxEq Z t ∧
    (t < q ∨ Z = X ∨ Isolated Z t) ∧ contacts Z t = k
  have hp : ∃ k, P k := by
    rcases hq.eq_or_lt with he | hl
    · have hxt : MaxLe X t := he.symm ▸ h
      exact ⟨_, X, hx, hit hxt (optimal X hx), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Y, hy, ey, Or.inl hl, rfl⟩
  obtain ⟨Z,hz,ez,why,sz⟩ := Nat.find_spec hp
  have blocked : Blocked Z t := by
    by_contra hn
    obtain ⟨W,hw,lw,iso,lt⟩ := hm Z t hz ez ht hn
    have pw : P (contacts W t) :=
      ⟨W,hw,hit lw (optimal W hw),Or.inr (Or.inr iso),rfl⟩
    exact (Nat.not_lt_of_ge (Nat.find_min' hp pw)) (lt.trans_eq sz)
  obtain ⟨eq,notIso,out⟩ := hc Z t hz ez ht hq blocked
  have same : Z = X := (why.resolve_left (not_lt_of_ge eq.ge)).resolve_right notIso
  subst Z
  subst t
  exact ⟨ez,out⟩

theorem verifiedM159 (hM151 : M151) (hM152 : M152) : M159 := by
  intro n hn q T hc
  exact reduce (hM151 hn q) (hM152 n) hc

end Sphere.Proofs
