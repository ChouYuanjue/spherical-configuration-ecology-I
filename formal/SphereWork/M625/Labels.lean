import SphereWork.M625.Angles
import SphereWork.M625.Edges

/-! # The pole pair, ten spokes and two sets of five equatorial edges -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


open Real

abbrev Label := Option ((Side × Rim) ⊕ (Side × Rim))

def ends : Label → I × I
  | none => (0,1)
  | some (.inl (p,i)) => (⟨p.val,by omega⟩,pentRingIndex i.val)
  | some (.inr (p,i)) => (pentRingIndex i.val,pentRingIndex (i.val+hop p))

def entry (W : Family) (e : Label) := edge W (ends e).1 (ends e).2

def originValue : Label → ℝ
  | none => -1
  | some (.inl _) => 0
  | some (.inr (p,_)) => if p = 0 then c1 else c2

theorem origin_entry {W : Family} {q : Plane} {f : ℝ → ℝ} {P : Plane → ℝ}
    (hw : reducedPent f (W q) P) (e : Label) : entry W e (q,0) = originValue e := by
  unfold entry edge
  simp only [ray_zero hw]
  rcases e with _ | (⟨p,i⟩|⟨p,i⟩)
  · simp [ends,originValue,bipyramid,inner_xyz]
  · simp only [ends,originValue,ringPoint]
    fin_cases p <;> simp [bipyramid,inner_xyz]
  · simp only [ends,originValue,ringPoint,inner_xyz]
    have hθ : θ (i.val+hop p) - θ i.val = (hop p:ℝ)*step := by
      unfold θ
      push_cast
      ring
    have hc : cos ((hop p:ℝ)*step) = if p = 0 then c1 else c2 := by
      fin_cases p
      · simpa [hop,step] using cos72
      · simpa [hop,step] using cos144
    rw [← hc,← hθ,cos_sub]
    ring

theorem spoke_entry {W : Family} {q : Plane} {f : ℝ → ℝ} {P : Plane → ℝ}
    (hw : reducedPent f (W q) P) (p : Side) (i : Rim) :
    radial (entry W (some (.inl (p,i)))) (q,0) = spokeRate p i := by
  fin_cases p
  · change radial (edge W 0 (pentRingIndex i.val)) (q,0) = _
    rw [edge_north hw]
    simp [spokeRate]
  · change radial (edge W 1 (pentRingIndex i.val)) (q,0) = _
    rw [edge_south hw]
    simp [spokeRate]

def ringSecondJet (W : Family) (p : Side) (i : Rim) :=
  radial (radial (entry W (some (.inr (p,i))))) 0

def RingSeparation (W : Family) : Prop := ∀ p : Side, Function.Injective (ringSecondJet W p)

theorem origin_types {e e' : Label} (hn : e ≠ e') (he : originValue e = originValue e') :
    (∃ p i q j, e = some (.inl (p,i)) ∧ e' = some (.inl (q,j))) ∨
    ∃ p i j, e = some (.inr (p,i)) ∧ e' = some (.inr (p,j)) := by
  have h₁ : 0 < c1 := by unfold c1; linarith [r5_bounds.1]
  have h₂ : -1 < c2 := by unfold c2; linarith [r5_bounds.2]
  have h₃ : c2 < 0 := by unfold c2; linarith [r5_bounds.1]
  rcases e with _ | (⟨p,i⟩|⟨p,i⟩) <;> rcases e' with _ | (⟨q,j⟩|⟨q,j⟩)
  · exact (hn rfl).elim
  · simp [originValue] at he
  · simp only [originValue] at he; split at he <;> linarith
  · simp [originValue] at he
  · exact Or.inl ⟨p,i,q,j,rfl,rfl⟩
  · simp only [originValue] at he; split at he <;> linarith
  · simp only [originValue] at he; split at he <;> linarith
  · simp only [originValue] at he; split at he <;> linarith
  · have ep : p = q := by
      fin_cases p <;> fin_cases q <;> norm_num [originValue] at he ⊢ <;> linarith
    subst q
    exact Or.inr ⟨p,i,j,rfl,rfl⟩

theorem separated_entries {W : Family} (hw : Reduced W) (hr : RingSeparation W)
    (e e' : Label) (hn : e ≠ e') : separated (entry W e) (entry W e') := by
  have ha (a : Label) : AnalyticAt ℝ (entry W a) 0 := hw.edge_analytic _ _
  obtain ⟨f,P,h₀⟩ := hw.2.self_of_nhds
  have hz (a : Label) : entry W a 0 = originValue a := origin_entry h₀ a
  by_cases he : originValue e = originValue e'
  · have hu : ∀ᶠ q in 𝓝 (0:Plane), entry W e (q,0) = entry W e' (q,0) := by
      filter_upwards [hw.2] with q hq
      obtain ⟨f,P,h⟩ := hq
      rw [origin_entry h,origin_entry h,he]
    apply separated.step (analytic_regular (ha e)) (analytic_regular (ha e')) hu
    have hb (a : Label) := radial_analytic (ha a)
    rcases origin_types hn he with ⟨p,i,q,j,rfl,rfl⟩ | ⟨p,i,j,rfl,rfl⟩
    · apply separated.base (hb _).continuousAt (hb _).continuousAt
      intro heq
      have hsp (u : Side) (k : Rim) : radial (entry W (some (.inl (u,k)))) 0 =
          spokeRate u k := spoke_entry h₀ _ _
      rw [hsp,hsp] at heq
      obtain ⟨rfl,rfl⟩ := spokeRate_inj heq
      exact hn rfl
    · apply separated.step (analytic_regular (hb _)) (analytic_regular (hb _))
      · filter_upwards [hw.2] with q hq
        obtain ⟨f,P,h⟩ := hq
        exact (edge_ring h _ _).trans (edge_ring h _ _).symm
      · apply separated.base (radial_analytic (hb _)).continuousAt
          (radial_analytic (hb _)).continuousAt
        intro heq
        have hij : i = j := hr p heq
        subst j
        exact hn rfl
  · exact separated.base (ha _).continuousAt (ha _).continuousAt (by rw [hz,hz]; exact he)

end
end Sphere.Proofs.M625
