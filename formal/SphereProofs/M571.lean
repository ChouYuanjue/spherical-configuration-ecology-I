import SphereTasks.Part5
import SphereWork.M571.Reduction
import SphereWork.M571.ModelData

noncomputable section
open scoped Topology RealInnerProductSpace BigOperators
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

lemma exclude (h570 : M570) (θ : ℝ) (hθ : θ∈Ioc (0:ℝ) (Real.pi/4))
    (e : ℕ → ℝ) (X : ℕ → Points 8)
    (he : ∀ n,0<e n ∧ e n≤1/2) (helim:Tendsto e atTop (𝓝 0))
    (hcap:∀ n,centerCap (1/3-e n) (X n))
    (hupper:∀ n,moment (X n) 2 ≤ 20/3+boundZ (1/3-e n)+(e n)^3)
    (hlim:Tendsto X atTop (𝓝 (sqmodel θ)))
    (hm:∀ n,mean (ringShift (X n) 0)=(mean (ringShift (X n) 0) 2) • zunit) : False := by
  classical
  let R := fun n i => ringShift (X n) i
  let q := fun n => 1/3-e n
  let H := fun n i => mean (R n i) 2
  let D := fun n => defect (X n) (q n)
  let Q := fun n => dev (X n) zunit
  let t := fun n => Real.sqrt (Q n)
  let F := fun n => refFrameError (X n) zunit (q n)
  have hMa (n) (i : Fin 2) : mean (R n i) = H n i • zunit := by
    fin_cases i
    · exact hm n
    · have hoo := opp_mean (hcap n).2.1
      change mean (ringShift (X n) 1) = mean (ringShift (X n) 1) 2 • zunit
      rw [hoo,hm];simp [PiLp.neg_apply,PiLp.smul_apply,zunit,xyz,neg_smul]
  have hgap n : D n<Q n ∧ F n<24*e n*Q n := by
    apply moment_gap (h:=H n 0) h570 (he n).1 (he n).2 (hcap n) north_unit _ (hupper n)
    rw [mean_ring0,hm,smul_smul]
  have hDn n : 0≤D n := deficit_nonneg (hcap n).2.2
  have hQn n : 0<Q n := lt_of_le_of_lt (hDn n) (hgap n).1
  have htn n : 0<t n := Real.sqrt_pos.mpr (hQn n)
  have ht2 n : (t n)^2 = Q n := Real.sq_sqrt (hQn n).le
  have hQ : Tendsto Q atTop (𝓝 0) := by
    simpa [Q,Function.comp_def,mod_dev] using dev_cont.continuousAt.tendsto.comp hlim
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hQ
  have hDt := def_dev_ratio hQ hDn (fun n => (hgap n).1)
  have hFn n : 0≤F n := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFt := frame_ratio helim hFn hQn (fun n => (hgap n).2)
  let V (n : ℕ) (i : Fin 2) := (t n)⁻¹ • alt (R n i)
  have hV n i : ‖V n i‖≤1 := by
    have h1 : ringDev (R n i) zunit ≤ Q n :=
      Finset.single_le_sum (f:=fun j => ringDev (R n j) zunit)
        (fun j _ => ring_dev_nonnegative _ _) (Finset.mem_univ i)
    rw [ring_dev] at h1
    have hz := ht2 n
    have hnorm : ‖alt (R n i)‖≤t n := by
      apply (sq_le_sq₀ (norm_nonneg _) (htn n).le).mp
      nlinarith only [h1,hz,sq_nonneg ‖alt (R n i)‖,
        sq_nonneg ⟪alt (R n i),zunit⟫,sq_nonneg ⟪diagA (R n i),zunit⟫,sq_nonneg ⟪diagB (R n i),zunit⟫]
    dsimp [V];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (htn n)),←div_eq_inv_mul,div_le_one (htn n)]
    exact hnorm
  have ball (n : ℕ) : V n ∈ Metric.closedBall (0 : Fin 2 → E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact hV n
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_closedBall (0 : Fin 2 → E) 1).tendsto_subseq (x:=V) ball
  have hRi i : Tendsto (fun n => R (φ n) i) atTop (𝓝 (ringShift (sqmodel θ) i)) :=
    (rc_cont i).continuousAt.tendsto.comp (hlim.comp hφ.tendsto_atTop)
  have hh i : Tendsto (fun n => H (φ n) i) atTop (𝓝 (Hsign i)) := by
    have hg := (EuclideanSpace.proj (𝕜:=ℝ) 2).continuous.continuousAt.tendsto.comp
      (mean_cont.continuousAt.tendsto.comp (hRi i))
    simpa [H,Function.comp_def,(model_data θ i).1,zunit,xyz,PiLp.smul_apply] using hg
  have layers (i : Fin 2) :
      ((⟪v i,Amod θ i⟫=0 ∧ ⟪v i,Bmod θ i⟫=0) ∧
      Tendsto (fun n => ringDev (R (φ n) i) zunit/(t (φ n))^2) atTop (𝓝 (4*(‖v i‖^2+(v i 2)^2))) ∧
      ∀ k, Tendsto (fun n => shadow k (R (φ n) i)/t (φ n)) atTop (𝓝 (limitShadow θ i k (v i)))) := by
    have hhi : Hsign i ≠ 0 := by fin_cases i <;> simp [Hsign,zpos.ne']
    have hdef n : defSum (q (φ n)) (R (φ n) i) ≤ D (φ n) :=
      Finset.single_le_sum (f:=fun j => defSum (q (φ n)) (R (φ n) j))
        (fun j _ => Finset.sum_nonneg (fun k _ => atom_nonneg (hcap _).2.2 j k)) (Finset.mem_univ i)
    have hrad : pp (diagA (ringShift (sqmodel θ) i)) (diagA (ringShift (sqmodel θ) i)) ≠ 0 := by
      rw [(model_data θ i).2.2.1,mod_pp];exact pow_ne_zero _ radpos.ne'
    have h := layer_limit (R:=fun n => R (φ n) i) (T:=ringShift (sqmodel θ) i)
      (q:=fun n => q (φ n)) (d:=fun n => D (φ n)) (t:=fun n => t (φ n))
      (hRi i) (hh i) hhi (fun n => htn _) (ht.comp hφ.tendsto_atTop)
      (fun n => hMa _ i) (fun n j => (hcap _).1.2 _) (fun n j => atom_nonneg (hcap _).2.2 i j)
      hdef (hDt.comp hφ.tendsto_atTop) ((continuous_apply i).continuousAt.tendsto.comp hv) hrad
    rw [(model_data θ i).2.2.1,(model_data θ i).2.2.2,mod_pp] at h
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  have hshadow k : limitShadow θ 0 k (v 0)+limitShadow θ 1 k (v 1)=0 := by
    have h := ((layers 0).2.2 k).add ((layers 1).2.2 k)
    have hz : Tendsto (fun n => (shadow k (R (φ n) 0)+shadow k (R (φ n) 1))/t (φ n)) atTop (𝓝 0) := by
      apply normsmall (fun n => htn (φ n)) (fun n => shadow_bound (q:=q (φ n)) (X:=X (φ n)) k)
      simpa [mul_div_assoc] using (tendsto_const_nhds (x:=(2:ℝ))).mul (hFt.comp hφ.tendsto_atTop)
    simp only [add_div] at hz;exact tendsto_nhds_unique h hz
  have van := endgame hθ v (fun i => (layers i).1) hshadow
  have res := (layers 0).2.1.add (layers 1).2.1
  simp [van] at res
  have hz (n : ℕ) : ringDev (R (φ n) 0) zunit/(t (φ n))^2 + ringDev (R (φ n) 1) zunit/(t (φ n))^2=1 := by
    rw [←add_div,ht2,div_eq_one_iff_eq (hQn _).ne']
    unfold Q dev;rw [Fin.sum_univ_two]
  have eq := tendsto_nhds_unique (res.congr' (Filter.Eventually.of_forall hz)) tendsto_const_nhds
  norm_num at eq

end Sphere.Work.M571
namespace Sphere.Proofs
open Sphere.Tasks
theorem verifiedM571 (hM569 : M569) (hM570 : M570) : M571 :=
  Sphere.Work.M571.reduction hM569 (Sphere.Work.M571.exclude hM570)
end Sphere.Proofs
