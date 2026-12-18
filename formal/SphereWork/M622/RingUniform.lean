import SphereWork.M622.Origin

/-! # Simultaneous control of the ten ring edges -/

namespace Sphere.Proofs.M622
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

open Real

def ringControl (ε : ℝ) (p : Param) : Prop :=
  ∀ h c : ℝ, h ≠ 0 → p = param h c → ∀ W P,
    reducedPent (tunedPent (h^2)⁻¹ c 0) W P →
    ∀ (i : Fin 5) (k : ℕ), (k = 1 ∨ k = 2) →
      |iteratedDeriv 2 (alongEdge W (axis (π/20))
        (pentRingIndex i.val) (pentRingIndex (i.val+k))) 0 -
        2*ringSecond i.val k (π/20)| < ε

theorem ring_control (hm : M610) (hs : M615) {W₀ : Plane → V} {P₀ : Plane → ℝ}
    (hw : reducedPent invOne W₀ P₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : Param), ringControl ε p := by
  let φ := π/20
  have hk (k : ℕ) (hk : k = 1 ∨ k = 2) :
      ∀ᶠ p in 𝓝 (0 : Param), ∀ i : Fin 5, ∀ h c : ℝ, h ≠ 0 → p = param h c →
        ∀ W P, reducedPent (tunedPent (h^2)⁻¹ c 0) W P →
          |iteratedDeriv 2 (alongEdge W (axis φ) (pentRingIndex i.val)
            (pentRingIndex (i.val+k))) 0 - 2*ringSecond i.val k φ| < ε := by
    refine eventually_all.mpr fun i => ?_
    let j := pentRingIndex i.val
    let l := pentRingIndex (i.val+k)
    have ht := (ring_continuous hm (axis φ) j l).tendsto
    have hbase : radial 2 (lineSecond hm (axis φ) j l) 0 =
        2 * ringSecond i.val k φ := ring_origin hm hs hw i k hk φ
    rw [hbase] at ht
    have hlim := Metric.tendsto_nhds.mp ht ε hε
    have he := ring_agreement hm (axis φ) (i := j) (j := l)
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    filter_upwards [hlim,he] with p hp hagr h c hh hp' W P hred
    rw [hagr h c hh hp' W P hred]
    exact (Real.dist_eq _ _ ▸ hp)
  filter_upwards [hk 1 (Or.inl rfl),hk 2 (Or.inr rfl)] with p h1 h2
  intro h c hh hp W P hred i k hk'
  rcases hk' with rfl|rfl
  · exact h1 i h c hh hp W P hred
  · exact h2 i h c hh hp W P hred

end
end Sphere.Proofs.M622
