import SphereWork.M560.Alignment
import Mathlib.Topology.Sequences

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M560
open Sphere Sphere.Tasks
/- Orientation and squared-distance estimates adapted from M616 (CC BY-NC 4.0). -/
lemma same_energy {n : ℕ} (f : ℝ → ℝ) {X Y : Points n}
    (h : shape X = shape Y) : Energy (dot f) X = Energy (dot f) Y :=
  Sphere.energy_eq_of_shape_eq _ (fun x y => by simp [dot,real_inner_comm x y])
    (fun Q x y => by simp [dot,Q.inner_map_map]) h

lemma aligned_cfg {n : ℕ} {X Y : Points n} (hx : X ∈ Copies Y)
    (hY : Configuration Y) : Configuration X := by
  obtain ⟨Q,σ,h⟩ := hx
  have hw : X = fun i => Q (Y (σ i)) := funext h
  rw [hw]
  exact ⟨Q.injective.comp (hY.1.comp σ.injective),fun i => by rw [Q.norm_map,hY.2]⟩

lemma sqdist_near {B Y Z : Points 8} {r : ℝ} (hr : 0 ≤ r)
    (hd : dist (shape Y) (shape B) ≤ r)
    (hz : ∀ W ∈ Copies Y, (∑ i, ‖Z i - B i‖^2) ≤ ∑ i, ‖W i - B i‖^2) :
    ‖Z-B‖ ≤ 3*r := by
  rw [dist_comm] at hd
  obtain ⟨Q,σ,h⟩ := (shape_dist_le_iff B Y hr).mp hd
  let W : Points 8 := fun i => Q (Y (σ i))
  have hW : W ∈ Copies Y := ⟨Q,σ,fun _ => rfl⟩
  have hsum : (∑ i, ‖Z i - B i‖^2) ≤ 8*r^2 := by
    calc
      _ ≤ ∑ i, ‖W i - B i‖^2 := hz W hW
      _ ≤ ∑ _i : Fin 8, r^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact h i) 2
      _ = _ := by simp
  rw [← dist_eq_norm]
  refine (dist_pi_le_iff (by positivity : 0 ≤ 3*r)).mpr fun i => ?_
  rw [dist_eq_norm]
  have hb : ‖Z i - B i‖^2 ≤ ∑ j, ‖Z j - B j‖^2 :=
    Finset.single_le_sum (f := fun j : Fin 8 => ‖Z j-B j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 3*r)).mp
  nlinarith only [hb.trans hsum, sq_nonneg r]



/-- A sequence of distinct improving competitors cannot approach a configuration
with positive Hessian modulo rotations when the exact second variation persists. -/
lemma no_close_improvers {X Y : ℕ → Points 8} {B : Points 8}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hX : ∀ n, Configuration (X n)) (hY : ∀ n, Configuration (Y n))
    (hS : ∀ n, Stationary (f n) (X n)) (hP : Nondegenerate g B)
    (hxlim : Tendsto X atTop (𝓝 B))
    (hdlim : Tendsto (fun n => dist (shape (Y n)) (shape (X n))) atTop (𝓝 0))
    (hq : ∀ {φ : ℕ → ℕ} {r : ℕ → ℝ} {u : ℕ → Points 8} {w : Points 8},
      StrictMono φ → Tendsto r atTop (𝓝 0) → Tendsto u atTop (𝓝 w) →
      Tendsto (fun k => Qenergy (f (φ k)) (X (φ k)) (r k,u k)) atTop (𝓝 (secondVar g B w)))
    (hbad : ∀ n, Energy (dot (f n)) (Y n) < Energy (dot (f n)) (X n)) : False := by
  classical
  choose Z hZ hmin hortho using fun n => nearest_horizontal (X n) (Y n)
  have hEq (n : ℕ) : shape (Z n) = shape (Y n) :=
    (shape_eq_iff _ _).mpr (hZ n)
  let ρ := fun n => ‖Z n - X n‖
  have hρ (n : ℕ) : 0 < ρ n := by
    apply norm_pos_iff.mpr
    intro h
    have eq := same_energy (f n) (hEq n)
    rw [sub_eq_zero.mp h] at eq
    exact (hbad n).ne eq.symm
  let v := fun n => (ρ n)⁻¹ • (Z n-X n)
  have hunit (n : ℕ) : ‖v n‖=1 := by
    rw [show v n = (ρ n)⁻¹ • (Z n-X n) by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hρ n))]
    exact inv_mul_cancel₀ (hρ n).ne'
  have hZv (n : ℕ) : Z n = X n+ρ n • v n := by
    dsimp [v]; rw [smul_inv_smul₀ (hρ n).ne',add_comm (X n),sub_add_cancel]
  have hZc (n : ℕ) : Configuration (Z n) := aligned_cfg (hZ n) (hY n)
  have he (n : ℕ) : Qenergy (f n) (X n) (ρ n,v n) ≤ 0 := by
    have h := Qenergy_identity (f:=f n) (v:=v n) (ρ n) (hX n).2
      (by rw [←hZv]; exact (hZc n).2) (hS n)
    rw [← hZv,same_energy (f n) (hEq n)] at h
    by_contra! hz
    linarith only [h,hbad n,mul_pos (sq_pos_of_pos (hρ n)) hz]
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hρ n).le)
      (fun n => sqdist_near (B:=X n) dist_nonneg le_rfl (hmin n)) ?_
    simpa using (tendsto_const_nhds (x:=(3:ℝ))).mul hdlim
  have hc : IsCompact (Metric.sphere (0 : Points 8) 1) := isCompact_sphere _ _
  obtain ⟨w,hw,φ,hφ,hwlim⟩ := hc.tendsto_subseq (x:=v) (fun n => by simp [hunit n])
  have hr0 := hρlim.comp hφ.tendsto_atTop
  have hXB := hxlim.comp hφ.tendsto_atTop
  have hvcomp (i : Fin 8) : Tendsto (fun n => v (φ n) i) atTop (𝓝 (w i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hwlim
  have hxcomp (i : Fin 8) : Tendsto (fun n => X (φ n) i) atTop (𝓝 (B i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hXB
  have ht : Tangent B w := by
    intro i
    have hh (n : ℕ) : 2*⟪X n i, v n i⟫ + ρ n*‖v n i‖^2 = 0 := by
      have h := radial_unit (v:=v n) (ρ n) (hX n).2 (by rw [←hZv]; exact (hZc n).2) i
      have hF : ρ n * (2*⟪X n i,v n i⟫+ρ n*‖v n i‖^2) = 0 := by nlinarith only [h]
      exact (mul_eq_zero.mp hF).resolve_left (hρ n).ne'
    have hlim : Tendsto (fun n => 2*⟪X (φ n) i,v (φ n) i⟫+ρ (φ n)*‖v (φ n) i‖^2)
        atTop (𝓝 (2*⟪B i,w i⟫+0*‖w i‖^2)) :=
      (tendsto_const_nhds.mul ((hxcomp i).inner (hvcomp i))).add (hr0.mul ((hvcomp i).norm.pow 2))
    rw [show (fun n => 2*⟪X (φ n) i,v (φ n) i⟫+ρ (φ n)*‖v (φ n) i‖^2) = fun _ : ℕ => 0 from funext fun n => hh (φ n)] at hlim
    linarith only [tendsto_nhds_unique hlim tendsto_const_nhds]
  have hnr : ¬Rotational B w := by
    rintro ⟨A,hA,haw⟩
    let T := fun z : Points 8 × Points 8 => ∑ i, ⟪z.2 i,A (z.1 i)⟫
    have hc : Continuous T := by
      have hAc : Continuous A := A.continuous_of_finiteDimensional
      unfold T
      apply continuous_finsetSum; intro i _
      exact ((continuous_apply i).comp continuous_snd).inner (hAc.comp ((continuous_apply i).comp continuous_fst))
    have hz (n : ℕ) : T (X n,v n)=0 := by
      have h := hortho n (fun i => A (X n i)) ⟨A,hA,fun _ => rfl⟩
      dsimp [T,v]
      simp only [real_inner_smul_left,←Finset.mul_sum]
      simpa only [Pi.sub_apply,mul_zero] using congrArg (fun t : ℝ => (ρ n)⁻¹ * t) h
    have hl : Tendsto (fun n => T (X (φ n),v (φ n))) atTop (𝓝 (T (B,w))) :=
      hc.continuousAt.tendsto.comp (hXB.prodMk_nhds hwlim)
    rw [show (fun n => T (X (φ n),v (φ n))) = fun _ : ℕ => 0 from funext fun n => hz (φ n)] at hl
    have hs : (∑ i, ‖w i‖^2) = 0 := by
      have z := tendsto_nhds_unique hl tendsto_const_nhds
      simpa only [T,←haw,real_inner_self_eq_norm_sq] using z
    have ww : w=0 := by
      funext i; change w i=0
      have hi := Finset.single_le_sum (f:=fun i : Fin 8 => ‖w i‖^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      rw [hs] at hi
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (w i)])
    simpa [ww] using hw
  exact (le_of_tendsto' (hq hφ hr0 hwlim) (fun n => he (φ n))).not_gt (hP w ht hnr)

end Sphere.Work.M560
