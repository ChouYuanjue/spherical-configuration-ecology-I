import SphereWork.M549.Turn

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Lift

def kernel (X : Points 8) (M : ℝ) (v : Points 8) : Prop :=
  ∀ i j, i ≠ j → ⟪X i,X j⟫ = M → edgeD X v i j = 0

def bars (X v : Points 8) : Prop := ∀ i, edgeD X v i (i+2) = 0
def locked (X : Points 8) (M : ℝ) : Prop := ∀ i, ⟪X i,X (i+2)⟫ = M
def OddPositive (f : ℝ → ℝ) (W : Weights) (X : Points 8) : Prop :=
  ∀ v, v ≠ 0 → normalSlice X v → bars X v → odd v → 0 < Q f W X v

lemma two_ne (i : Fin 8) : i ≠ i+2 := by revert i; decide
lemma plus_paired (v) : paired (v + T v) := by
  apply T_eq.mp
  rw [map_add,T_T,add_comm]
lemma minus_odd (v) : odd (v - T v) := by
  apply T_neg.mp
  rw [map_sub,T_T,neg_sub]

variable {X v : Points 8} {M : ℝ} {f : ℝ → ℝ} {W : Weights}

lemma T_kernel (p : paired X) (k : kernel X M v) : kernel X M (T v) := by
  intro i j h e
  rw [T_edge p]
  exact k _ _ (fun a => h (add_right_cancel a)) ((T_inner p _ _).trans e)

lemma kernel.bars_of (k : kernel X M v) (s : locked X M) : bars X v :=
  fun i => k _ _ (two_ne i) (s i)

lemma T_bars (p : paired X) (b : bars X v) : bars X (T v) := by
  intro i
  rw [T_edge p,add_right_comm i]
  exact b _

lemma even_stationary (p : paired X) (h : Symmetric W)
    (e : ∀ u, Tangent X u → bars X u → paired u → D f W X u = 0)
    (hv : Tangent X v) (b : bars X v) : D f W X v = 0 := by
  have u : Tangent X (v + T v) := (tanSub X).add_mem hv (T_tangent p hv)
  have a : bars X (v + T v) := fun i => by rw [edgeD_add,b i,T_bars p b i,add_zero]
  have r := e _ u a (plus_paired v)
  rw [map_add,D_turn p h] at r
  linarith

lemma split_positive (p : paired X) (s : locked X M) (h : Symmetric W)
    (ev : ∀ u, u ≠ 0 → normalSlice X u → kernel X M u → paired u → 0 < Q f W X u)
    (od : OddPositive f W X) (ne : v ≠ 0) (hv : normalSlice X v) (hk : kernel X M v) :
    0 < Q f W X v := by
  have m := normal_iff.mpr hv
  have n := normal_iff.mpr (T_normal p hv)
  have b := T_kernel p hk
  have a : kernel X M (v + T v) := fun i j h e => by
    rw [edgeD_add,hk i j h e,b i j h e,add_zero]
  have c : kernel X M (v - T v) := fun i j h e => by
    rw [edgeD_sub,hk i j h e,b i j h e,sub_zero]
  have e : v + T v ≠ 0 → 0 < Q f W X (v + T v) :=
    fun t => ev _ t (normal_iff.mp ((normal X).add_mem m n)) a (plus_paired v)
  have o : v - T v ≠ 0 → 0 < Q f W X (v - T v) :=
    fun t => od _ t (normal_iff.mp ((normal X).sub_mem m n)) (c.bars_of s) (minus_odd v)
  have u := Q_parallelogram f W X v (T v)
  rw [Q_turn p h] at u
  by_cases z : v + T v = 0
  · have nz : v - T v ≠ 0 := by
      intro q
      rw [← sub_eq_zero.mp q] at z
      rw [← two_smul ℝ] at z
      exact ne ((smul_eq_zero.mp z).resolve_left (by norm_num))
    rw [z,Q_zero] at u
    linarith [o nz]
  by_cases t : v - T v = 0
  · rw [t,Q_zero] at u
    linarith [e z]
  linarith [e z,o t]

lemma full_positive (p : paired X) (s : locked X M) (h : Symmetric W)
    (ev : ∀ u, u ≠ 0 → normalSlice X u → kernel X M u → paired u → 0 < Q f W X u)
    (od : OddPositive f W X) (stat : Stationary f W X) (cfg : Configuration X)
    (rank : FullRank X) (tv : Tangent X v) (nr : ¬ Rotational X v) (hk : kernel X M v) :
    0 < Q f W X v := by
  obtain ⟨w,a,hw,rfl⟩ := tangent_split cfg rank tv
  rw [Q_rot stat cfg.2]
  apply split_positive p s h ev od _ hw
  · intro i j b c
    have e := hk i j b c
    rwa [edgeD_add,edgeD_rot,add_zero] at e
  · intro z
    rw [z,zero_add] at nr
    exact nr (rot_mem.mp ⟨a,rfl⟩)

end Contact

end Sphere.Proofs.M549Work
