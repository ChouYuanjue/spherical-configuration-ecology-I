import SphereWork.M549.Support
import SphereWork.M549.Multiplier

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! At each point in the chart the selected edges have affine values.
All the other adjacent faces remain strict. -/
namespace Family.Chart
open Contact
variable {ℓ : ℝ} {P : Family ℓ} (C : P.Chart)

def ip (δ : ℝ) (z : Coord) (i j : Fin 8) := ⟪C.view δ z i,C.view δ z j⟫

structure Profile (δ : ℝ) (z : Coord) : Prop where
  good : nearBase (params δ (C.inv δ z))
  lowX : C.ip δ z 0 1 < cap δ
  lowY : C.ip δ z 3 4 < cap δ
  slackX : P.p ≠ 1 → C.ip δ z 2 3 < cap δ
  slackY : P.q ≠ 1 → C.ip δ z 1 2 < cap δ
  rawX : P.p = 1 → C.ip δ z 2 3 = cap δ + factor δ * (z.1-1)
  rawY : P.q = 1 → C.ip δ z 1 2 = cap δ + factor δ * (z.2.1-1)
  far : ∀ i, C.ip δ z i (i+3) < cap δ ∧ C.ip δ z i (i+4) < cap δ

lemma profile_near (h : P.strict) :
    ∀ᶠ p in 𝓝 ((0:ℝ),P.center), 0 < p.1 → C.Profile p.1 p.2 := by
  filter_upwards [C.view_good,C.right,C.tendsto.eventually (P.inactive_near h),
    C.view_tendsto.eventually near_far] with p g r i f d
  let z := C.inv p.1 p.2
  have exactFace (j) : C.ip p.1 p.2 (startEdge j) (endEdge j) - cap p.1 =
      factor p.1 * scaledFace j p.1 z := by
    have v := face_exact j p.1 z
    rw [face_inner j g] at v
    exact v
  have off (j) (a : scaledFace j p.1 z < 0) :
      C.ip p.1 p.2 (startEdge j) (endEdge j) < cap p.1 := by
    rw [← sub_neg,exactFace]
    exact mul_neg_of_pos_of_neg (factor_pos d) a
  refine ⟨g,off 0 i.1,off 3 i.2.1,fun u => off 2 (i.2.2.1 u),fun u => off 1 (i.2.2.2 u),
    ?_,?_,?_⟩
  · intro u
    have a : 1 + scaledFace 2 p.1 z = p.2.1 := by
      simpa [rect,u] using congrArg Prod.fst r
    exact eq_add_of_sub_eq' ((exactFace 2).trans (congrArg (factor p.1 * ·) (by linarith)))
  · intro u
    have a : 1 + scaledFace 1 p.1 z = p.2.2.1 := by
      simpa [rect,u] using congrArg (fun z : Coord => z.2.1) r
    exact eq_add_of_sub_eq' ((exactFace 1).trans (congrArg (factor p.1 * ·) (by linarith)))
  · intro j
    have b : codeQ < cap p.1 := lt_add_of_pos_right _ d
    exact ⟨(f j).1.trans b,(f j).2.trans b⟩

variable {C} {δ : ℝ} {z : Coord}

lemma Profile.cfg (b : C.Profile δ z) : Configuration (C.view δ z) := config_at b.good
lemma Profile.locked (b : C.Profile δ z) : Contact.locked (C.view δ z) (cap δ) := lock b.good

lemma Profile.tightX (b : C.Profile δ z) (c : C.Critical δ z) (u : P.p = 1) :
    C.ip δ z 2 3 = cap δ := by simp [b.rawX u,c.tight.1 u]
lemma Profile.tightY (b : C.Profile δ z) (c : C.Critical δ z) (u : P.q = 1) :
    C.ip δ z 1 2 = cap δ := by simp [b.rawY u,c.tight.2 u]

lemma Profile.adjacent (b : C.Profile δ z) (d : 0 < δ) (c : C.Critical δ z) :
    Adjacent (C.view δ z) (cap δ) (C.mx δ z) (C.my δ z) := by
  refine ⟨b.lowX,b.lowY,?_,?_,b.far⟩
  · by_cases u : P.p = 1
    · exact .on (b.tightX c u) ((C.mx_active d c).1 u)
    exact .off (b.slackX u) (((C.mx_active d c).2 u).1)
  · by_cases u : P.q = 1
    · exact .on (b.tightY c u) ((C.my_active d c).1 u)
    exact .off (b.slackY u) (((C.my_active d c).2 u).1)

end Family.Chart

end Sphere.Proofs.M549Work
