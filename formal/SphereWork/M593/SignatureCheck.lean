import SphereWork.M593.Core

noncomputable section
open Real
open scoped BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Work.M593

/-! Verbatim copies of the pinned upstream declarations in
`ThomsonCompact/Main/Bridge.lean` lines 22-68, with the theorem statement of
`ThomsonCompact/Main/Final.lean` lines 46-51 collected as `UpstreamStatement`. -/
namespace Upstream

abbrev Point := EuclideanSpace ℝ (Fin 3)

def IsConfiguration (Y : Fin 8 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

def E (s : ℝ) (Y : Fin 8 → Point) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
    if s = 0 then -log ‖Y i - Y j‖ else ‖Y i - Y j‖ ^ (-s)

def Congruent (Y Z : Fin 8 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 8)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMinimizer (s : ℝ) (Z : Fin 8 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E s Z ≤ E s Y ∧ (E s Y = E s Z ↔ Congruent Y Z)

def X (a : ℝ) : Fin 8 → Point :=
  let r := √(1 - a)
  let h := √a
  let d := r / √2
  ![!₂[r, 0, h], !₂[0, r, h], !₂[-r, 0, h], !₂[0, -r, h],
    !₂[d, d, -h], !₂[-d, d, -h], !₂[-d, -d, -h], !₂[d, -d, -h]]

def dA (a : ℝ) : ℝ := 2 * (1 - a)
def dB (a : ℝ) : ℝ := 4 * (1 - a)
def dC (a : ℝ) : ℝ := 2 - √2 + (2 + √2) * a
def dD (a : ℝ) : ℝ := 2 + √2 + (2 - √2) * a

def F (s a : ℝ) : ℝ :=
  let q := 1 + s / 2
  16 * dA a ^ (-q) + 16 * dB a ^ (-q)
    - 8 * (2 + √2) * dC a ^ (-q) - 8 * (2 - √2) * dD a ^ (-q)

def UpstreamStatement : Prop :=
  ∃ a : ℝ → ℝ,
    (∀ s ≥ (0 : ℝ), a s ∈ Set.Ioo 0 1 ∧
      ∀ b ∈ Set.Ioo (0 : ℝ) 1, F s b = 0 ↔ b = a s) ∧
    a 0 = (2 * √58 - 13) / 7 ∧
    ∀ s ≥ (0 : ℝ), IsUniqueMinimizer s (X (a s))

end Upstream

/-- The local point family agrees with the upstream one by definition. -/
theorem square_eq_upstream (a : ℝ) : square a = Upstream.X a := rfl

/-- The local unordered-pair energy agrees with the upstream one by definition. -/
theorem externalE_eq_upstream (s : ℝ) (Y : Points 8) :
    externalE s Y = Upstream.E s Y := rfl

/-- Exact conversion from the pinned upstream theorem type to the local bundled input. -/
theorem fromUpstreamExact (h : Upstream.UpstreamStatement) : EightInput := by
  obtain ⟨a, ha, _, hm⟩ := h
  intro s hs
  obtain ⟨hz, hcmp⟩ := hm s hs
  refine ⟨a s, (ha s hs).1, hz, fun Y hY => ?_⟩
  obtain ⟨hle, he⟩ := hcmp Y hY
  exact ⟨hle, he.mp⟩

/-- The exact upstream signature yields M593 through the compiled conditional bridge. -/
theorem M593_fromUpstreamExact (h : Upstream.UpstreamStatement) : M593 :=
  M593_of_EightInput (fromUpstreamExact h)

end Sphere.Work.M593
