import SphereWork.M571.Cube
import SphereWork.M571.Plane
import SphereWork.M571.Representatives
import Mathlib.Topology.Sequences

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

/-- Reduce a hypothetical failure to ordered two-square layers with one fixed
nonzero limiting twist and an exact vertical mean axis. -/
lemma reduction (h569 : M569) (no_twist : ∀ (θ : ℝ) (_ : θ ∈ Ioc (0:ℝ) (Real.pi/4))
    (e : ℕ → ℝ) (X : ℕ → Points 8),
    (∀ n, 0<e n ∧ e n≤1/2) → Tendsto e atTop (𝓝 0) →
    (∀ n, centerCap (1/3-e n) (X n)) →
    (∀ n, moment (X n) 2 ≤ 20/3+boundZ (1/3-e n)+(e n)^3) →
    Tendsto X atTop (𝓝 (sqmodel θ)) →
    (∀ n, mean (ringShift (X n) 0) = (mean (ringShift (X n) 0) 2) • zunit) → False) : M571 := by
  classical
  intro s hs r hr
  by_contra hn
  have freq : ∃ᶠ e in 𝓝[>] (0:ℝ), ∃ X, centerCapMin (s e) (1/3-e) X ∧ r ≤ dist (shape X) (shape cubeRep) := by
    apply Filter.Frequently.mono (Filter.not_eventually.mp hn)
    intro e hh; push Not at hh;exact hh
  let a := fun n : ℕ => (1:ℝ)/(n+1)
  have ha n : 0<a n := by dsimp [a];positivity
  have ha1 n : a n ≤ 1 := by dsimp [a];apply (div_le_one (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have halim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ex n : ∃ (e : ℝ) (X : Points 8) (Y : Points 8),
      0<e ∧ e<a n ∧ e≤1/2 ∧ centerCapMin (s e) (1/3-e) X ∧
      r ≤ dist (shape X) (shape cubeRep) ∧ moment X 2 ≤ 20/3+boundZ (1/3-e)+e^3 ∧
      Configuration Y ∧ Squares Y ∧ dist (shape X) (shape Y) < a n := by
    have hlt : ∀ᶠ e in 𝓝[>] (0:ℝ), e < min (a n) (1/2) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (ha n) (by norm_num)))
    have hpositive : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := self_mem_nhdsWithin
    obtain ⟨e,⟨X,hX,hh⟩,hnear,hpos,ht⟩ := (freq.and_eventually
      ((h569 s hs (a n) (ha n)).and (hpositive.and hlt))).exists
    have he0 : 0<e := hpos
    obtain ⟨hm,Y,hy,hsy,hdy⟩ := hnear.2 X hX
    refine ⟨e,X,Y,he0,(lt_min_iff.mp ht).1,(lt_min_iff.mp ht).2.le,hX,hh,?_,hy,hsy,hdy⟩
    exact hm.trans (add_le_add le_rfl (mul_le_of_le_one_left (pow_nonneg he0.le _) (ha1 n)))
  choose e X Y he heA he1 hX hdist hm hy hsY hdy using ex
  obtain ⟨θ,hθ,eqθ⟩ : ∃ (θ : ℕ → ℝ), (∀ n, θ n∈Icc (0:ℝ) (Real.pi/4)) ∧
    ∀ n,shape (sqmodel (θ n)) = shape (Y n) := by
      choose θ hθ eqθ using fun n => model_shape (hy n) (hsY n)
      exact ⟨θ,hθ,eqθ⟩
  obtain ⟨τ,hτ,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq (x:=θ) hθ
  have hl (n : ℕ) : ∃ Z ∈ Copies (X n), dist Z (sqmodel (θ n)) ≤ a n := by
    have hd : dist (shape (sqmodel (θ n))) (shape (X n)) ≤ a n := by
      rw [eqθ n,dist_comm];exact (hdy n).le
    obtain ⟨Q,σ,hm⟩ := (shape_dist_le_iff _ _ (ha n).le).mp hd
    refine ⟨fun i => Q (X n (σ i)),⟨Q,σ,fun _ => rfl⟩,(dist_pi_le_iff (ha n).le).mpr fun i => ?_⟩
    rw [dist_comm,dist_eq_norm];exact hm i
  choose Z hZX hdZ using hl
  have hZ : Tendsto (fun n => Z (φ n)) atTop (𝓝 (sqmodel τ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun n => dist (Z (φ n)) (sqmodel (θ (φ n)))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun n => hdZ (φ n)) (halim.comp hφ.tendsto_atTop)
    have h2 := tendsto_iff_dist_tendsto_zero.mp (model_cont.continuousAt.tendsto.comp hlim)
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (sqmodel (θ (φ n))) _)
    simpa using h1.add h2
  have htpos : 0<τ := by
    by_contra! h; have eq : τ=0 := le_antisymm h hτ.1
    have hh := shape_cont.continuousAt.tendsto.comp hZ
    rw [eq,cube_shape] at hh
    have hg := tendsto_iff_dist_tendsto_zero.mp hh
    have hnot := ge_of_tendsto' hg (fun n => by
      change r ≤ dist (shape (Z (φ n))) (shape cubeRep)
      rw [(shape_eq_iff _ _).mpr (hZX _)];exact hdist _)
    exact hr.not_ge hnot
  have el : Tendsto (fun n => e (φ n)) atTop (𝓝 0) :=
    (squeeze_zero (fun n => (he n).le) (fun n => (heA n).le) halim).comp hφ.tendsto_atTop
  apply no_twist τ ⟨htpos,hτ.2⟩ (fun n => e (φ n)) (fun n => oriented (Z (φ n)))
    (fun n => ⟨he _,he1 _⟩) el
  · intro n;exact cap_copy (cap_copy (hX _).1 (hZX _)) (oriented_copy _)
  · intro n;rw [moment_copy (oriented_copy _),moment_copy (hZX _)];exact hm _
  · exact oriented_lim hZ
  · intro n;rw [oriented_mean,meanZ]

end Sphere.Work.M571
