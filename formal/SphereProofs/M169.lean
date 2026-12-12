import SphereTasks.Part1TamGraph

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

theorem verifiedM169 (hM160 : M160) (hM161 : M161) (hM162 : M162) (hM163 : M163)
    (hM164 : M164) (hM165 : M165) (hM166 : M166) (hM167 : M167) (hM168 : M168) : M169 := by
  intro n hn G hG
  obtain ⟨k, f, hk, hkn, hf, he, p, hp, hd⟩ := hM160 hn G hG
  obtain ⟨q, hq, hdeg, hord⟩ := hM161 _ hp hd
  obtain ⟨A, ha, hs⟩ := hM162 hn hk hkn hf _ hq hdeg hord
  have hc : branchCover k f := by
    by_cases h : k ≤ 7
    · exact hM163 k f hk h hf he
    have h8 : k = 8 := by omega
    subst k
    have casesF : f = 0 ∨ f = 2 ∨ f = 4 ∨ f = 6 ∨ f = 8 := by omega
    rcases casesF with rfl | rfl | rfl | rfl | rfl
    · exact hM164
    · exact hM165
    · exact hM166
    · exact hM167
    · exact hM168
  obtain ⟨D, hsize, r, hr⟩ := hc hn hkn _ hq A ha hs
  exact ⟨D, hsize, (r.trans q).trans p, hr⟩

end Sphere.Proofs
