import SphereWork.M549.Probe

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Lift

def EvenSpan (X : Points 8) (V : Coord →L[ℝ] Points 8) : Prop :=
  ∀ v, Tangent X v → bars X v → paired v → ∃ w a, v = V w + rot X a

private lemma paired_vertical {X : Points 8} (p : paired X) (t : ℝ) :
    paired (rot X (xyz 0 0 t)) := by
  intro i
  change spin (xyz 0 0 t) (X (i+4)) = halfO (spin (xyz 0 0 t) (X i))
  simp [p i,half_eq,spin,hz,xyz_apply0,xyz_apply1,xyz_apply2]

private lemma paired_sub {u v : Points 8} (p : paired u) (q : paired v) : paired (u-v) :=
  T_eq.mp (by rw [map_sub,T_eq.mpr p,T_eq.mpr q])

/-- The three observations separate the even velocities once the azimuth
of point zero has been fixed by a vertical infinitesimal rotation. -/
lemma span_ring {a b h e c s : ℝ} (g : Good a b h e c s) (V : Coord →L[ℝ] Points 8)
    (d : ∀ w, Tangent (ring8 a b h e c s) (V w) ∧ bars (ring8 a b h e c s) (V w) ∧
      paired (V w) ∧ fixAngle (V w) = 0)
    (r : Function.Surjective (fun w => read (V w))) :
    EvenSpan (ring8 a b h e c s) V := by
  let X := ring8 a b h e c s
  intro v tv bv pv
  let z := xyz 0 0 (v 0 1 / R a)
  have q : paired (rot X z) := paired_vertical (paired_ring _ _ _ _ _ _) _
  have k : fixAngle (rot X z) = fixAngle v := by
    change spin z (X 0) 1 = v 0 1
    simp [spin,z,X,ring8_0,xyz_apply0,xyz_apply1,xyz_apply2,div_mul_cancel₀ _ g.Ra.ne']
  obtain ⟨w,e⟩ := r (read (v-rot X z))
  obtain ⟨tw,bw,pw,fw⟩ := d w
  have m : (v-rot X z) - V w = 0 := by
    apply read_injective g
    · exact (tanSub X).sub_mem ((tanSub X).sub_mem tv (tangent_rot X z)) tw
    · intro i
      rw [edgeD_sub,edgeD_sub,edgeD_rot,bv i,bw i,sub_zero,sub_zero]
    · exact paired_sub (paired_sub pv q) pw
    · rw [map_sub]; exact sub_eq_zero.mpr e.symm
    · rw [map_sub,map_sub,k,fw,sub_self,sub_zero]
  exact ⟨w,z,sub_eq_iff_eq_add.mp (sub_eq_zero.mp m)⟩

end Contact

end Sphere.Proofs.M549Work
