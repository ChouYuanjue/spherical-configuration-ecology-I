import SphereTasks.Part1TamCases
import SphereTasks.Part5

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

theorem verifiedM189 (hM517 : M517) (hM186 : M186) (hM187 : M187) : M189 := by
  intro X t hx he ht hm hb
  have root := hM517.1
  have hs := Real.sqrt_nonneg 2
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2 : Real.sqrt 2 ≤ 3/2 := by nlinarith
  have hq : codeM ≤ codeQ := by
    unfold codeQ
    apply (le_div_iff₀ (by linarith : 0 < 1 + 2 * Real.sqrt 2)).2
    have lo := root.1
    have hi := root.2.1
    nlinarith
  rcases hM186 X t ⟨hx,he,ht,hm.trans hq,hb⟩ (.inl ⟨rfl,root,hm⟩) with ⟨_,rfl,hD⟩ | ⟨h,_,_⟩
  · exact ⟨rfl,hM187.1 X hD⟩
  · exact ((by decide : (7 : ℕ) ≠ 8) h).elim

end Sphere.Proofs
