import SphereWork.M549.Faces
import SphereWork.M549.Local
import SphereWork.M549.Exist

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

def admissible (δ : ℝ) (z : Coord) : Prop := ∀ i : Fin 4, scaledFace i δ z ≤ 0

lemma admissible_iff {δ : ℝ} {z : Coord} (hδ : 0 < δ) (hp : nearBase (params δ z)) :
    admissible δ z ↔ MaxLe (shapeAt δ z) (cap δ) := by
  have b (i) : scaledFace i δ z ≤ 0 ↔ face i (params δ z) ≤ cap δ := by
    rw [← sub_nonpos (a := face i (params δ z)),face_exact,← mul_le_mul_iff_right₀ (factor_pos hδ),mul_zero]
  constructor
  · intro h
    let p := params δ z
    have m : 0 ≤ p.1 := (add_pos q_pos hδ).le
    have e : shapeAt δ z = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := inHalf_hgt p
    rw [e]
    exact maxLe_ring8 hp (hAH p m) (hBE p m) ((b 0).mp (h 0)) ((b 3).mp (h 3))
      ((b 1).mp (h 1)) ((b 2).mp (h 2))
  · intro h i
    rw [b i,face_inner i hp]
    exact maxLe_ne h (by fin_cases i <;> decide)

lemma config_at {δ : ℝ} {z : Coord} (hp : nearBase (params δ z)) :
    Configuration (shapeAt δ z) := by
  let p := params δ z
  have e : shapeAt δ z = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := inHalf_hgt p
  rw [e]
  exact hp.config

lemma interior_feasible {z : Coord} (hx : |z.1| < 1) (hy : |z.2.1| < 1) :
    ∀ᶠ δ in 𝓝 (0:ℝ), nearBase (params δ z) ∧ admissible δ z := by
  have h : Tendsto (fun δ : ℝ => (δ,z)) (𝓝 0) (𝓝 (0,z)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  apply (h.eventually (params_good z)).and
  refine eventually_all.mpr fun i => ?_
  have f : scaledFace i 0 z < 0 := by
    obtain ⟨x₁,x₂⟩ := abs_lt.mp hx
    obtain ⟨y₁,y₂⟩ := abs_lt.mp hy
    rw [EdgeJet.at_zero]
    fin_cases i <;> simp <;> linarith
  exact (h.eventually ((face_smooth i z).continuousAt.eventually_lt continuousAt_const f)).mono
    fun _ he => he.le

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

def wins (δ : ℝ) (z : Coord) := capMin (P.g δ) (cap δ) (shapeAt δ z)

lemma compare {δ : ℝ} {z : Coord} (hd : 0 < δ) (ht : Jet.A (P.J δ) = 2*ℓ*radius δ^2)
    (hz : P.wins δ z) {y : Coord} (hp : nearBase (params δ y)) (hy : admissible δ y) :
    P.cost δ z ≤ P.cost δ y := by
  have h := hz.2.2 _ (config_at hp) ((admissible_iff hd hp).mp hy)
  rw [P.exact_cost ht,P.exact_cost ht] at h
  exact (mul_le_mul_iff_right₀ (pow_pos (rad_pos hd) 4)).mp (le_of_add_le_add_left h)

lemma bound_and_existence :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), (∃ X : Points 8, capMin (P.g δ) (cap δ) X) ∧
      ∀ z, P.wins δ z → P.cost δ z ≤ 0 := by
  have h0 := interior_feasible (z := 0) (by simp) (by simp)
  filter_upwards [self_mem_nhdsWithin,h0.filter_mono nhdsWithin_le_nhds,
    cap_near.filter_mono nhdsWithin_le_nhds,P.tunedJet.filter_mono nhdsWithin_le_nhds]
    with δ hd h hc ht
  refine ⟨capMin_exists (P.whole δ).continuous hc.2 (config_at h.1)
    ((admissible_iff hd h.1).mp h.2),?_⟩
  intro z hz
  simpa [cost,uh,vh] using P.compare hd ht hz h.1 h.2

end Family

end Sphere.Proofs.M549Work
