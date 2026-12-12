import SphereTasks.Part1TamCases
import SphereTasks.Part1TamGraph
import SphereTasks.Part1TamLocal

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

theorem verifiedM186 (hM154 : M154) (hM155 : M155) (hM156 : M156) (hM157 : M157) (hM169 : M169) (hM180 : M180) (hM181 : M181) (hM182 : M182) (hM183 : M183) (hM184 : M184) (hM185 : M185) : M186 := by
  intro n X t h b
  have hn : n = 7 ∨ n = 8 := b.imp And.left And.left
  have L : LocalFacts X t := ⟨hM154 X t h, hM155 X t h, hM157 X t h⟩
  obtain ⟨D, hD⟩ := hM169 hn _ (hM156 X t h)
  obtain ⟨h8A,h8B,h8C,h8D,h8E,h8I⟩ := hM183
  obtain ⟨h8F,h8G,h8J,h8L⟩ := hM184
  obtain ⟨h8H,h8K,h8M⟩ := hM185
  cases D with
  | g6A => exact (hM180 X t h b L hD).elim
  | g7A =>
    obtain ⟨hn7,he⟩ := hM181 X t h b L hD
    exact .inl ⟨hn7,he,hD⟩
  | g7B => exact (hM182 X t h b L hD).elim
  | g8A =>
    obtain ⟨hn8,he⟩ := h8A X t h b L hD
    exact .inr ⟨hn8,he,hD⟩
  | g8B => exact (h8B X t h b L hD).elim
  | g8C => exact (h8C X t h b L hD).elim
  | g8D => exact (h8D X t h b L hD).elim
  | g8E => exact (h8E X t h b L hD).elim
  | g8F => exact (h8F X t h b L hD).elim
  | g8G => exact (h8G X t h b L hD).elim
  | g8H => exact (h8H X t h b L hD).elim
  | g8I => exact (h8I X t h b L hD).elim
  | g8J => exact (h8J X t h b L hD).elim
  | g8K => exact (h8K X t h b L hD).elim
  | g8L => exact (h8L X t h b L hD).elim
  | g8M => exact (h8M X t h b L hD).elim

end Sphere.Proofs
