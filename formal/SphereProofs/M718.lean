import SphereTasks.Part4
import SphereTasks.Part7
import SphereFinite

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM718 (hM717 : M717) (hM401 : M401) : M718 := by
  intro V X u hV hx hu hfixed
  -- 取零常数项，弦长势与内积势在每个合法构型上能量相等。
  let f : ℝ → ℝ := fun t => V (2 - 2*t)
  have hs : Spectrum f := ⟨V, hV, 0, fun t _ => (add_zero (f t)).symm⟩
  have hvf : (fun d => f (1 - d/2)) = V := by
    funext d
    change V (2 - 2*(1 - d/2)) = V d
    congr 1
    ring
  have he (Y : Points 7) (hy : Configuration Y) :
      Energy (dot f) Y = Energy (chord V) Y := by
    rw [← chord_energy_eq Y hy f, hvf]
  have hm : Minimum (dot f) X := by
    refine ⟨hx.1, ?_⟩
    intro Y hy
    rw [he X hx.1, he Y hy]
    exact hx.2 Y hy
  obtain ⟨c, hc, hsum⟩ := hM401 f hs
  have hseries : ShiftSeries f := by
    refine ⟨c, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), ?_, ?_⟩
    · exact fun j hj => (hc j (lt_of_lt_of_le (by decide : 0 < 4) hj)).le
    · exact fun t ht ht' => (hsum t ⟨ht, ht'⟩).1
  exact hM717 f X u hseries hm hu hfixed

end Sphere.Proofs
