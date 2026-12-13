import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM347 (hM332 : M332) (hM334 : M334) (hM335 : M335) (hM341 : M341) (hM342 : M342) (hM345 : M345) (hM346 : M346) : M347 := by
  intro X hX hd
  have design : design8 X := ⟨hX, hd⟩
  have recover (cap : MaxLe X (1/3)) : Squares X := by
    have hc : capped8 X := ⟨design, cap⟩
    obtain ⟨h, best, upper⟩ := (hM334 X design).2.2
    have lower := (hM335 X hc).2.2 h best
    have near := hM345 X h hc best
    have mid := hM342 X h hc best
    have far := hM341 X h hc best
    have heq : h = 1 := by
      by_contra! hne
      have pos : 0 < 1-h := by grind
      rcases le_total (1-h) (1/100) with h₁ | h₁
      · exact near ⟨pos, h₁⟩
      rcases le_total (1-h) (1/20) with h₂ | h₂
      · exact mid ⟨h₁, h₂⟩
      · exact far ⟨h₂, by linarith⟩
    exact hM346 X hc (heq ▸ best)
  constructor
  · by_cases cap : MaxLe X (1/3)
    · obtain ⟨i, j, hij, eq⟩ := (hM332 X hX (recover cap)).2.2
      exact ⟨i, j, hij, eq.le⟩
    · unfold MaxLe at cap
      push Not at cap
      obtain ⟨i, j, hij, hgt⟩ := cap
      exact ⟨i, j, hij, hgt.le⟩
  · refine ⟨fun h => recover h.1, ?_⟩
    intro squares
    obtain ⟨cap, i, j, hij, eq⟩ := (hM332 X hX squares).2
    exact ⟨cap, i, j, hij, eq.symm⟩

end Sphere.Proofs
