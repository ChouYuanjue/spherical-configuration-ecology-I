import SphereWork.M437.Cycle
import SphereWork.M437.Angles
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
namespace Sphere.Proofs.M437Polar
open Sphere.Tasks Sphere.Proofs.M437Cycle
open scoped BigOperators RealInnerProductSpace

private lemma inner3 (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

/- The axis-alignment argument adapts M411 (Runcheng Zhang, 8cdb862), CC BY-NC 4.0. -/
/-- Polar coordinates through an orthogonal reflection taking the north pole
to the third coordinate axis. An argument at zero horizontal norm is allowed. -/
private lemma projection (X : Points 8) (hX : Configuration X) (e : E) (he : ‖e‖ = 1) :
    ∃ θ : Fin 8 → ℝ, (∀ i, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi) ∧
      ∀ i j,
        ⟪X i,X j⟫ = Real.sqrt (1-⟪X i,e⟫^2)*Real.sqrt (1-⟪X j,e⟫^2)*
          Real.cos (θ j-θ i) + ⟪X i,e⟫*⟪X j,e⟫ := by
  let p := xyz 0 0 1
  have hp : ‖e‖ = ‖p‖ := by
    rw [he]
    have h : ‖p‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner3]
      change (0:ℝ)*0+0*0+1*1 = 1
      norm_num
    nlinarith [norm_nonneg p]
  let Q : O := (Submodule.span ℝ ({e-p} : Set E))ᗮ.reflection
  have hQ : Q e = p := Submodule.reflection_sub hp
  let Z : Fin 8 → E := fun i => Q (X i)
  let u : Fin 8 → ℂ := fun i => ⟨Z i 0,Z i 1⟩
  let z : Fin 8 → ℝ := fun i => ⟪X i,e⟫
  have hz (i : Fin 8) : Z i 2 = z i := by
    unfold z Z
    rw [← Q.inner_map_map (X i) e, hQ, inner3]
    change Q (X i) 2 = Q (X i) 0*0+Q (X i) 1*0+Q (X i) 2*1
    ring
  have hu (i : Fin 8) : ‖u i‖ = Real.sqrt (1-z i^2) := by
    have h : ⟪Z i,Z i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq,show ‖Z i‖ = 1 from (Q.norm_map (X i)).trans (hX.2 i), one_pow]
    rw [inner3,hz i] at h
    have h2 : ‖u i‖^2 = 1-z i^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change Z i 0*Z i 0+Z i 1*Z i 1 = _
      linarith
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨fun i => (u i).arg, fun i => ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,?_⟩
  intro i j
  change _ = _ * _ * Real.cos ((u j).arg-(u i).arg) + z i*z j
  rw [← hu i,← hu j,← Q.inner_map_map (X i) (X j)]
  change ⟪Z i,Z j⟫ = _
  have hd := Sphere.Proofs.M437Angles.complex_dot (u i) (u j)
  change Z i 0*Z j 0+Z i 1*Z j 1 = _ at hd
  rw [inner3,hz i,hz j,hd]

structure Polar (X : Points 8) where
  C : Cycle
  opposite : X C.south = -X C.north
  height : Fin 6 → ℝ
  north_inner : ∀ i, ⟪X (C.site i), X C.north⟫ = height i
  height_bound : ∀ i, |height i| ≤ 1
  gap : Fin 6 → ℝ
  gap_nonneg : ∀ i, 0 ≤ gap i
  gap_sum : (∑ i, gap i) = 2
  adjacent : ∀ i,
    ⟪X (C.site i), X (C.site (step i))⟫ =
      Real.sqrt (1-height i^2)*Real.sqrt (1-height (step i)^2)*Real.cos (Real.pi*gap i) +
        height i*height (step i)

lemma exists_polar (X : Points 8) (hX : Configuration X) (h : hasOpposite X) :
    Nonempty (Polar X) := by
  obtain ⟨p,q,hpq,hopp⟩ := h
  obtain ⟨C,hp,hq⟩ := exists_cycle p q hpq
  have hop : X C.south = -X C.north := by rw [hp,hq,hopp,neg_neg]
  obtain ⟨θ,hθ,hform⟩ := projection X hX (X C.north) (hX.2 _)
  let t : Fin 6 → ℝ := fun i => θ (C.site i)
  obtain ⟨σ,g,hgn,hgs,hgc⟩ := Sphere.Proofs.M437Angles.cyclic_gaps t
    (fun i => (hθ (C.site i)).1) (fun i => (hθ (C.site i)).2)
  let sites : Fin 6 ↪ Fin 8 :=
    ⟨fun i => C.site (σ i), fun _ _ h => σ.injective (C.site.injective h)⟩
  let D : Cycle :=
    { C with
      site := sites
      site_ne_north := fun i => C.site_ne_north (σ i)
      site_ne_south := fun i => C.site_ne_south (σ i) }
  let z : Fin 6 → ℝ := fun i => ⟪X (D.site i), X D.north⟫
  refine ⟨⟨D,hop,z,fun _ => rfl,?_,g,hgn,hgs,?_⟩⟩
  · intro i
    simpa [z,hX.2] using abs_real_inner_le_norm (X (D.site i)) (X D.north)
  · intro i
    have hc : Real.cos (Real.pi*g i) =
        Real.cos (θ (C.site (σ (step i)))-θ (C.site (σ i))) := hgc i
    change _ = _ * _ * Real.cos (Real.pi * g i) + _
    rw [hc]
    exact hform (C.site (σ i)) (C.site (σ (step i)))

lemma south_inner {X : Points 8} (P : Polar X) (i : Fin 6) :
    ⟪X (P.C.site i), X P.C.south⟫ = -P.height i := by
  rw [P.opposite,inner_neg_right,P.north_inner]

lemma polar_inner {X : Points 8} (hX : Configuration X) (P : Polar X) :
    ⟪X P.C.north, X P.C.south⟫ = -1 := by
  rw [P.opposite, inner_neg_right, real_inner_self_eq_norm_sq, hX.2, one_pow]

def near {X : Points 8} (P : Polar X) (i : Fin 6) : Fin 8 :=
  if 0 ≤ P.height i then P.C.north else P.C.south

lemma near_pole {X : Points 8} (P : Polar X) (i : Fin 6) :
    near P i = P.C.north ∨ near P i = P.C.south := by
  unfold near
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma near_inner {X : Points 8} (P : Polar X) (i : Fin 6) :
    ⟪X (P.C.site i), X (near P i)⟫ = |P.height i| := by
  unfold near
  split_ifs with h
  · rw [P.north_inner, abs_of_nonneg h]
  · rw [south_inner, abs_of_neg (lt_of_not_ge h)]

end Sphere.Proofs.M437Polar
