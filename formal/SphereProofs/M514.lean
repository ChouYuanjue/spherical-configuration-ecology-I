import SphereTasks.Part5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks Filter
open scoped BigOperators Topology

namespace M514Work

private def addEquiv (a b : ℕ) : Vec (a + b) ≃L[ℝ] Vec a × Vec b where
  toFun u := (fun i => u (Fin.castAdd b i), fun j => u (Fin.natAdd a j))
  invFun p := Fin.addCases (motive := fun _ => ℝ) p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by
    funext r
    refine Fin.addCases (motive := fun r =>
      Fin.addCases (motive := fun _ => ℝ)
        (fun i => u (Fin.castAdd b i)) (fun j => u (Fin.natAdd a j)) r = u r)
      (fun i => by simp) (fun j => by simp) r
  right_inv p := by
    ext i <;> simp
  continuous_toFun :=
    (continuous_pi fun i => continuous_apply (Fin.castAdd b i)).prodMk
      (continuous_pi fun j => continuous_apply (Fin.natAdd a j))
  continuous_invFun := by
    refine continuous_pi fun r => ?_
    refine Fin.addCases (motive := fun r =>
      Continuous (fun p : Vec a × Vec b => Fin.addCases (motive := fun _ => ℝ) p.1 p.2 r))
      (fun i => by simp; exact (continuous_apply i).comp continuous_fst)
      (fun j => by simp; exact (continuous_apply j).comp continuous_snd) r

private def coordEquiv (d k n : ℕ) : Vec (d + k + n) ≃L[ℝ] MultiCoord d k n where
  toFun u :=
    (fun i => u (Fin.castAdd n (Fin.castAdd k i)),
      fun j => u (Fin.castAdd n (Fin.natAdd d j)),
      fun l => u (Fin.natAdd (d + k) l))
  invFun p :=
    Fin.addCases (motive := fun _ => ℝ)
      (Fin.addCases (motive := fun _ => ℝ) p.1 p.2.1) p.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by
    funext r
    refine Fin.addCases (motive := fun r =>
      Fin.addCases (motive := fun _ => ℝ)
        (Fin.addCases (motive := fun _ => ℝ)
          (fun i => u (Fin.castAdd n (Fin.castAdd k i)))
          (fun j => u (Fin.castAdd n (Fin.natAdd d j))))
        (fun l => u (Fin.natAdd (d + k) l)) r = u r)
      (fun q => Fin.addCases (motive := fun q =>
        Fin.addCases (motive := fun _ => ℝ)
          (Fin.addCases (motive := fun _ => ℝ)
            (fun i => u (Fin.castAdd n (Fin.castAdd k i)))
            (fun j => u (Fin.castAdd n (Fin.natAdd d j))))
          (fun l => u (Fin.natAdd (d + k) l)) (Fin.castAdd n q) = u (Fin.castAdd n q))
        (fun i => by simp) (fun j => by simp) q)
      (fun l => by simp) r
  right_inv p := by
    apply Prod.ext
    · funext i; simp
    · apply Prod.ext <;> funext j <;> simp
  continuous_toFun :=
    (continuous_pi fun i => continuous_apply _).prodMk
      ((continuous_pi fun j => continuous_apply _).prodMk
        (continuous_pi fun l => continuous_apply _))
  continuous_invFun := by
    refine continuous_pi fun r => ?_
    refine Fin.addCases (motive := fun r =>
      Continuous (fun p : MultiCoord d k n =>
        Fin.addCases (motive := fun _ => ℝ)
          (Fin.addCases (motive := fun _ => ℝ) p.1 p.2.1) p.2.2 r))
      (fun q => Fin.addCases (motive := fun q =>
        Continuous (fun p : MultiCoord d k n =>
          Fin.addCases (motive := fun _ => ℝ)
            (Fin.addCases (motive := fun _ => ℝ) p.1 p.2.1) p.2.2 (Fin.castAdd n q)))
        (fun i => by simp; exact (continuous_apply i).comp continuous_fst)
        (fun j => by
          simp
          exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)) q)
      (fun l => by
        simp
        exact (continuous_apply l).comp (continuous_snd.comp continuous_snd)) r

private lemma norm_vec_sq_le_sum_sq {N : ℕ} (u : Vec N) :
    ‖u‖ ^ 2 ≤ ∑ r : Fin N, (u r) ^ 2 := by
  let S := Real.sqrt (∑ r : Fin N, (u r) ^ 2)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ r : Fin N, (u r) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h_le : ‖u‖ ≤ S := by
    rw [pi_norm_le_iff_of_nonneg hS_nonneg]
    intro r
    have hsq : (u r) ^ 2 ≤ S ^ 2 := by
      rw [hS_sq]
      exact Finset.single_le_sum (f := fun j => (u j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u r), sq_abs (u r)]
  nlinarith [norm_nonneg u]

private lemma sum_sq_addCases {a b : ℕ} (u : Vec a) (v : Vec b) :
    ∑ r : Fin (a + b), (Fin.addCases (motive := fun _ => ℝ) u v r) ^ 2 =
      (∑ i : Fin a, (u i) ^ 2) + (∑ j : Fin b, (v j) ^ 2) := by
  rw [Fin.sum_univ_add]
  simp

private lemma tendsto_sum_fin {m : ℕ} (f : Fin m → ℕ → ℝ) (g : Fin m → ℝ)
    (hf : ∀ ℓ, Tendsto (f ℓ) atTop (𝓝 (g ℓ))) :
    Tendsto (fun q => ∑ ℓ : Fin m, f ℓ q) atTop (𝓝 (∑ ℓ : Fin m, g ℓ)) := by
  have hgen : ∀ s : Finset (Fin m),
      Tendsto (fun q => ∑ ℓ ∈ s, f ℓ q) atTop (𝓝 (∑ ℓ ∈ s, g ℓ)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

private lemma contDiffOn_sum_fin {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {m : ℕ} {s : Set E'} (f : Fin m → E' → ℝ)
    (hf : ∀ ℓ, ContDiffOn ℝ 2 (f ℓ) s) :
    ContDiffOn ℝ 2 (fun z => ∑ ℓ : Fin m, f ℓ z) s := by
  have hgen : ∀ fs : Finset (Fin m),
      ContDiffOn ℝ 2 (fun z => ∑ ℓ ∈ fs, f ℓ z) s := by
    intro fs
    classical
    induction fs using Finset.induction_on with
    | empty => simpa using contDiffOn_const (c := (0 : ℝ))
    | @insert a fs ha ih =>
      have hsum : (fun z => ∑ ℓ ∈ insert a fs, f ℓ z) =
          fun z => f a z + ∑ ℓ ∈ fs, f ℓ z := by
        funext z
        exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a).add ih
  exact hgen Finset.univ

private lemma momentPenalty_contDiffOn {d k n m : ℕ} (D : Vec d) (b : ℝ)
    (T : MultiCoord d k n → Vec m) (P : MultiCoord d k n → ℝ)
    {s : Set (MultiCoord d k n)} (hT : ContDiffOn ℝ 2 T s) (hP : ContDiffOn ℝ 2 P s) :
    ContDiffOn ℝ 2 (momentPenalty D b T P) s := by
  have hfst : ContDiff ℝ 2 (fun q : MultiCoord d k n => q.1) :=
    (ContinuousLinearMap.fst ℝ (Vec d) (Vec k × Vec n)).contDiff
  have h1 : ContDiffOn ℝ 2 (fun q : MultiCoord d k n => (∑ i : Fin d, D i * q.1 i ^ 2) / 2) s := by
    have hsum : ContDiffOn ℝ 2 (fun q : MultiCoord d k n => ∑ i : Fin d, D i * q.1 i ^ 2) s := by
      refine contDiffOn_sum_fin _ fun i => ?_
      have hi : ContDiff ℝ 2 (fun q : MultiCoord d k n => q.1 i) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Vec d) (Vec k × Vec n))).contDiff
      exact contDiffOn_const.mul (hi.contDiffOn.pow 2)
    simpa only [div_eq_mul_inv] using hsum.mul contDiffOn_const
  have h2 : ContDiffOn ℝ 2
      (fun q : MultiCoord d k n => b * (∑ ℓ : Fin m, (T q ℓ) ^ 2) / 2) s := by
    have hsum : ContDiffOn ℝ 2 (fun q : MultiCoord d k n => ∑ ℓ : Fin m, (T q ℓ) ^ 2) s := by
      refine contDiffOn_sum_fin _ fun ℓ => ?_
      have hTℓ : ContDiffOn ℝ 2 (fun q : MultiCoord d k n => T q ℓ) s :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).contDiff.comp_contDiffOn hT
      exact hTℓ.pow 2
    simpa only [div_eq_mul_inv] using (contDiffOn_const.mul hsum).mul contDiffOn_const
  exact (h1.add h2).add hP

private lemma fderiv_momentPenalty_eval {d k n m : ℕ} (D : Vec d) (b : ℝ)
    (T : MultiCoord d k n → Vec m) (P : MultiCoord d k n → ℝ) (z : MultiCoord d k n)
    (hT : DifferentiableAt ℝ T z) (hP : DifferentiableAt ℝ P z) (v : MultiCoord d k n) :
    fderiv ℝ (momentPenalty D b T P) z v =
      (∑ i : Fin d, D i * z.1 i * v.1 i) +
        b * (∑ ℓ : Fin m, T z ℓ * fderiv ℝ T z v ℓ) + fderiv ℝ P z v := by
  have hcoord (i : Fin d) : DifferentiableAt ℝ (fun q : MultiCoord d k n => q.1 i) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Vec d) (Vec k × Vec n))).differentiableAt
  have h1d : DifferentiableAt ℝ
      (fun q : MultiCoord d k n => (∑ i : Fin d, D i * q.1 i ^ 2) / 2) z := by
    have hsum : DifferentiableAt ℝ (fun q : MultiCoord d k n => ∑ i : Fin d, D i * q.1 i ^ 2) z := by
      refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.const_mul ?_ (D i)
      convert DifferentiableAt.mul (hcoord i) (hcoord i) using 1
      ext q; simp [sq]
    simpa only [div_eq_mul_inv] using DifferentiableAt.mul_const hsum (2⁻¹ : ℝ)
  have h2d : DifferentiableAt ℝ
      (fun q : MultiCoord d k n => b * (∑ ℓ : Fin m, (T q ℓ) ^ 2) / 2) z := by
    have hsum : DifferentiableAt ℝ (fun q : MultiCoord d k n => ∑ ℓ : Fin m, (T q ℓ) ^ 2) z := by
      refine DifferentiableAt.fun_sum fun ℓ _ => ?_
      have hTℓ : DifferentiableAt ℝ (fun q : MultiCoord d k n => T q ℓ) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).differentiableAt.comp z hT
      convert DifferentiableAt.mul hTℓ hTℓ using 1
      ext q; simp [sq]
    simpa only [div_eq_mul_inv] using
      DifferentiableAt.mul_const (DifferentiableAt.const_mul hsum b) (2⁻¹ : ℝ)
  have hF_diff : DifferentiableAt ℝ (momentPenalty D b T P) z :=
    DifferentiableAt.add (DifferentiableAt.add h1d h2d) hP
  let γ : ℝ → MultiCoord d k n := fun t => z + t • v
  have hγ : HasDerivAt γ v 0 := by
    have hs : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hs
    exact hs.const_add z
  have hγ0 : γ 0 = z := by simp [γ]
  have hF_deriv : HasDerivAt (fun t => momentPenalty D b T P (γ t))
      (fderiv ℝ (momentPenalty D b T P) z v) 0 := by
    have hFd : DifferentiableAt ℝ (momentPenalty D b T P) (γ 0) := by rwa [hγ0]
    have hc := hFd.hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [hγ0] at hc
  have h1 : HasDerivAt (fun t => (∑ i : Fin d, D i * (γ t).1 i ^ 2) / 2)
      (∑ i : Fin d, D i * z.1 i * v.1 i) 0 := by
    have hsum : HasDerivAt (fun t => ∑ i : Fin d, D i * (γ t).1 i ^ 2)
        (∑ i : Fin d, D i * (z.1 i * v.1 i + v.1 i * z.1 i)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hc : HasDerivAt (fun t : ℝ => (γ t).1 i) (v.1 i) 0 := by
        simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const (v.1 i)).const_add (z.1 i))
      have hmul := (hc.mul hc).const_mul (D i)
      convert hmul using 1
      · funext t; simp [sq]
      · rw [hγ0]; ring
    have hdiv := hsum.div_const 2
    convert hdiv using 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : HasDerivAt (fun t => b * (∑ ℓ : Fin m, (T (γ t) ℓ) ^ 2) / 2)
      (b * ∑ ℓ : Fin m, T z ℓ * fderiv ℝ T z v ℓ) 0 := by
    have hsum : HasDerivAt (fun t => ∑ ℓ : Fin m, (T (γ t) ℓ) ^ 2)
        (∑ ℓ : Fin m, (T z ℓ * fderiv ℝ T z v ℓ + fderiv ℝ T z v ℓ * T z ℓ)) 0 := by
      refine HasDerivAt.fun_sum fun ℓ _ => ?_
      have hTℓ : HasFDerivAt (fun q : MultiCoord d k n => T q ℓ)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).comp (fderiv ℝ T z))
          (γ 0) := by
        rw [hγ0]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).hasFDerivAt.comp
          z hT.hasFDerivAt
      have hdℓ : HasDerivAt (fun t => T (γ t) ℓ) (fderiv ℝ T z v ℓ) 0 :=
        hTℓ.comp_hasDerivAt 0 hγ
      convert hdℓ.mul hdℓ using 1
      · funext t; simp [sq]
      · rw [hγ0]; ring
    have hdiv := (hsum.const_mul b).div_const 2
    convert hdiv using 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  have h3 : HasDerivAt (fun t => P (γ t)) (fderiv ℝ P z v) 0 := by
    have hP' : HasFDerivAt P (fderiv ℝ P z) (γ 0) := by
      rw [hγ0]
      exact hP.hasFDerivAt
    exact hP'.comp_hasDerivAt 0 hγ
  have hsum_deriv : HasDerivAt (fun t => momentPenalty D b T P (γ t))
      ((∑ i : Fin d, D i * z.1 i * v.1 i) +
        b * (∑ ℓ : Fin m, T z ℓ * fderiv ℝ T z v ℓ) + fderiv ℝ P z v) 0 :=
    (h1.add h2).add h3
  exact hF_deriv.unique hsum_deriv

private lemma hessAt_momentPenalty_eval {d k n m : ℕ} (D : Vec d) (b : ℝ)
    (T : MultiCoord d k n → Vec m) (P : MultiCoord d k n → ℝ)
    {r : ℝ} (hT : ContDiffOn ℝ 2 T (Metric.ball 0 r))
    (hP : ContDiffOn ℝ 2 P (Metric.ball 0 r))
    {z : MultiCoord d k n} (hz : z ∈ Metric.ball (0 : MultiCoord d k n) r)
    (v : MultiCoord d k n) :
    hessAt (momentPenalty D b T P) z v =
      (∑ i : Fin d, D i * (v.1 i) ^ 2) +
        b * (∑ ℓ : Fin m, (fderiv ℝ T z v ℓ) ^ 2) +
        (∑ ℓ : Fin m, (b * T z ℓ) * (fderiv ℝ (fderiv ℝ T) z v v ℓ)) +
        hessAt P z v := by
  have hT_diff : ∀ q ∈ Metric.ball (0 : MultiCoord d k n) r, DifferentiableAt ℝ T q := fun q hq =>
    (hT.differentiableOn (by decide) q hq).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  have hP_diff : ∀ q ∈ Metric.ball (0 : MultiCoord d k n) r, DifferentiableAt ℝ P q := fun q hq =>
    (hP.differentiableOn (by decide) q hq).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  have hF_cd : ContDiffOn ℝ 2 (momentPenalty D b T P) (Metric.ball 0 r) :=
    momentPenalty_contDiffOn D b T P hT hP
  have hfF_cd : ContDiffOn ℝ 1 (fderiv ℝ (momentPenalty D b T P)) (Metric.ball 0 r) :=
    (hF_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
      fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
  have hfF_diff : DifferentiableAt ℝ (fderiv ℝ (momentPenalty D b T P)) z :=
    (hfF_cd.differentiableOn (by decide) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hfT_cd : ContDiffOn ℝ 1 (fderiv ℝ T) (Metric.ball 0 r) :=
    (hT.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
      fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
  have hfT_diff : DifferentiableAt ℝ (fderiv ℝ T) z :=
    (hfT_cd.differentiableOn (by decide) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hfP_cd : ContDiffOn ℝ 1 (fderiv ℝ P) (Metric.ball 0 r) :=
    (hP.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
      fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
  have hfP_diff : DifferentiableAt ℝ (fderiv ℝ P) z :=
    (hfP_cd.differentiableOn (by decide) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  let γ : ℝ → MultiCoord d k n := fun t => z + t • v
  have hγ : HasDerivAt γ v 0 := by
    have hs : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hs
    exact hs.const_add z
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_ball : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.ball (0 : MultiCoord d k n) r := by
    have hcont : ContinuousAt γ 0 := hγ.continuousAt
    rw [ContinuousAt, hγ0] at hcont
    exact hcont.eventually (Metric.isOpen_ball.mem_nhds hz)
  have hlhs_deriv : HasDerivAt (fun t => fderiv ℝ (momentPenalty D b T P) (γ t) v)
      (hessAt (momentPenalty D b T P) z v) 0 := by
    have hfF0 : DifferentiableAt ℝ (fderiv ℝ (momentPenalty D b T P)) (γ 0) := by rwa [hγ0]
    have hc : HasDerivAt (fun t => fderiv ℝ (momentPenalty D b T P) (γ t))
        (fderiv ℝ (fderiv ℝ (momentPenalty D b T P)) z v) 0 := by
      have hcomp := hfF0.hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hγ0] at hcomp
    have happ := hc.clm_apply (hasDerivAt_const 0 v)
    simpa [hessAt, hγ0] using happ
  have hrhs_ev : (fun t => fderiv ℝ (momentPenalty D b T P) (γ t) v) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => (∑ i : Fin d, D i * (γ t).1 i * v.1 i) +
        b * (∑ ℓ : Fin m, T (γ t) ℓ * fderiv ℝ T (γ t) v ℓ) + fderiv ℝ P (γ t) v) := by
    filter_upwards [hγ_ball] with t ht
    exact fderiv_momentPenalty_eval D b T P (γ t) (hT_diff _ ht) (hP_diff _ ht) v
  have hrhs_deriv_1 : HasDerivAt (fun t => ∑ i : Fin d, D i * (γ t).1 i * v.1 i)
      (∑ i : Fin d, D i * (v.1 i) ^ 2) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hc : HasDerivAt (fun t : ℝ => (γ t).1 i) (v.1 i) 0 := by
      simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const (v.1 i)).const_add (z.1 i))
    have hm := (hc.const_mul (D i)).mul_const (v.1 i)
    convert hm using 1
    ring
  have hrhs_deriv_2 : HasDerivAt (fun t => b * ∑ ℓ : Fin m, T (γ t) ℓ * fderiv ℝ T (γ t) v ℓ)
      (b * (∑ ℓ : Fin m, (fderiv ℝ T z v ℓ) ^ 2) +
        ∑ ℓ : Fin m, (b * T z ℓ) * (fderiv ℝ (fderiv ℝ T) z v v ℓ)) 0 := by
    have hsum : HasDerivAt (fun t => ∑ ℓ : Fin m, T (γ t) ℓ * fderiv ℝ T (γ t) v ℓ)
        (∑ ℓ : Fin m, ((fderiv ℝ T z v ℓ) ^ 2 +
          T z ℓ * (fderiv ℝ (fderiv ℝ T) z v v ℓ))) 0 := by
      refine HasDerivAt.fun_sum fun ℓ _ => ?_
      have hTℓ : HasFDerivAt (fun q : MultiCoord d k n => T q ℓ)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).comp (fderiv ℝ T z))
          (γ 0) := by
        rw [hγ0]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).hasFDerivAt.comp
          z (hT_diff z hz).hasFDerivAt
      have hd1 : HasDerivAt (fun t => T (γ t) ℓ) (fderiv ℝ T z v ℓ) 0 :=
        hTℓ.comp_hasDerivAt 0 hγ
      have hfT0 : DifferentiableAt ℝ (fderiv ℝ T) (γ 0) := by rwa [hγ0]
      have hd2_clm : HasDerivAt (fun t => fderiv ℝ T (γ t))
          (fderiv ℝ (fderiv ℝ T) z v) 0 := by
        have hcomp := hfT0.hasFDerivAt.comp_hasDerivAt 0 hγ
        rwa [hγ0] at hcomp
      have hd2_vec : HasDerivAt (fun t => fderiv ℝ T (γ t) v)
          (fderiv ℝ (fderiv ℝ T) z v v) 0 := by
        simpa [hγ0] using hd2_clm.clm_apply (hasDerivAt_const 0 v)
      have hd2 : HasDerivAt (fun t => fderiv ℝ T (γ t) v ℓ)
          (fderiv ℝ (fderiv ℝ T) z v v ℓ) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).hasFDerivAt.comp_hasDerivAt
          0 hd2_vec
      convert hd1.mul hd2 using 1
      · rw [hγ0]; ring
    convert hsum.const_mul b using 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  have hrhs_deriv_3 : HasDerivAt (fun t => fderiv ℝ P (γ t) v) (hessAt P z v) 0 := by
    have hfP0 : DifferentiableAt ℝ (fderiv ℝ P) (γ 0) := by rwa [hγ0]
    have hc : HasDerivAt (fun t => fderiv ℝ P (γ t)) (fderiv ℝ (fderiv ℝ P) z v) 0 := by
      have hcomp := hfP0.hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hγ0] at hcomp
    simpa [hessAt, hγ0] using hc.clm_apply (hasDerivAt_const 0 v)
  have hlhs_eq := (hrhs_deriv_1.add hrhs_deriv_2).add hrhs_deriv_3
  have heq := hlhs_deriv.unique (hlhs_eq.congr_of_eventuallyEq hrhs_ev)
  rw [heq]
  ring

private lemma fderiv2_T_vertical_zero {d k n m : ℕ}
    (T : MultiCoord d k n → Vec m)
    (hT_cd : ContDiffAt ℝ 2 T 0) (hT_zero : ∀ᶠ u in 𝓝 (0 : Vec n), T (0, 0, u) = 0)
    (y : Vec n) :
    fderiv ℝ (fderiv ℝ T) 0 (0, 0, y) (0, 0, y) = 0 := by
  let v : MultiCoord d k n := (0, 0, y)
  let γ : ℝ → MultiCoord d k n := fun t => t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  obtain ⟨uT, huT, hcdT⟩ := hT_cd.contDiffOn (m := 2) le_rfl (by decide)
  obtain ⟨rT, hrT_pos, hrT_sub⟩ := Metric.mem_nhds_iff.mp huT
  have hcdT_ball : ContDiffOn ℝ 2 T (Metric.ball 0 rT) := hcdT.mono hrT_sub
  have hfT_cd : ContDiffOn ℝ 1 (fderiv ℝ T) (Metric.ball 0 rT) :=
    (hcdT_ball.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
      fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
  have hfT_diff : DifferentiableAt ℝ (fderiv ℝ T) 0 :=
    (hfT_cd.differentiableOn (by decide) 0 (Metric.mem_ball_self hrT_pos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrT_pos))
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hd_g : HasDerivAt (fun t => fderiv ℝ T (γ t) v)
      (fderiv ℝ (fderiv ℝ T) 0 v v) 0 := by
    have hfT0 : DifferentiableAt ℝ (fderiv ℝ T) (γ 0) := by rwa [hγ0]
    have hc : HasDerivAt (fun t => fderiv ℝ T (γ t)) (fderiv ℝ (fderiv ℝ T) 0 v) 0 := by
      have hcomp := hfT0.hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hγ0] at hcomp
    simpa [hγ0] using hc.clm_apply (hasDerivAt_const 0 v)
  obtain ⟨rT₀, hrT₀_pos, hrT₀_ball⟩ := Metric.mem_nhds_iff.mp hT_zero
  have hg_ev_zero : (fun t => fderiv ℝ T (γ t) v) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have hcont_y : ContinuousAt (fun t : ℝ => t • y) 0 :=
      continuousAt_id.smul continuousAt_const
    have hy_ev : ∀ᶠ t in 𝓝 (0 : ℝ), t • y ∈ Metric.ball (0 : Vec n) rT₀ :=
      (by simpa [ContinuousAt] using hcont_y : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 0)).eventually
        (Metric.ball_mem_nhds 0 hrT₀_pos)
    have hγ_ball : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.ball (0 : MultiCoord d k n) rT :=
      (by
        have hc : ContinuousAt γ 0 := hγ.continuousAt
        rw [ContinuousAt, hγ0] at hc
        exact hc : Tendsto γ (𝓝 0) (𝓝 0)).eventually (Metric.ball_mem_nhds 0 hrT_pos)
    filter_upwards [hy_ev, hγ_ball] with t ht ht_ball
    have hT_diff_t : DifferentiableAt ℝ T (γ t) :=
      (hcdT_ball.differentiableOn (by decide) (γ t) ht_ball).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht_ball)
    have hγ_eq : γ t = (0, 0, t • y) := by
      apply Prod.ext
      · simp [γ, v]
      · apply Prod.ext <;> simp [γ, v]
    have hd_lhs : HasDerivAt (fun s => T (0, 0, (t + s) • y)) (fderiv ℝ T (γ t) v) 0 := by
      have hψ : HasDerivAt (fun s : ℝ => ((0 : Vec d), (0 : Vec k), (t + s) • y)) v 0 := by
        have h1 : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add t
        have h2 : HasDerivAt (fun s : ℝ => (t + s) • y) y 0 := by
          simpa using h1.smul_const y
        exact (hasDerivAt_const (0 : ℝ) (0 : Vec d)).prodMk
          ((hasDerivAt_const (0 : ℝ) (0 : Vec k)).prodMk h2)
      have hψ0 : ((0 : Vec d), (0 : Vec k), (t + (0 : ℝ)) • y) = γ t := by
        rw [add_zero, ← hγ_eq]
      have hTd0 : DifferentiableAt ℝ T ((0, 0, (t + (0 : ℝ)) • y)) := by rwa [hψ0]
      have hc := hTd0.hasFDerivAt.comp_hasDerivAt 0 hψ
      rwa [hψ0] at hc
    have hcont_ts : Tendsto (fun s : ℝ => (t + s) • y) (𝓝 0) (𝓝 (t • y)) := by
      have h1 : ContinuousAt (fun s : ℝ => (t + s) • y) 0 :=
        ((continuousAt_const.add continuousAt_id).smul continuousAt_const)
      simpa [ContinuousAt] using h1
    have hs_ev : (fun s : ℝ => T (0, 0, (t + s) • y)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), (t + s) • y ∈ Metric.ball (0 : Vec n) rT₀ :=
        hcont_ts.eventually (Metric.isOpen_ball.mem_nhds ht)
      exact hmem.mono fun s hs => hrT₀_ball hs
    have hd_rhs : HasDerivAt (fun s : ℝ => T (0, 0, (t + s) • y)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : Vec m)).congr_of_eventuallyEq hs_ev
    exact hd_lhs.unique hd_rhs
  have hd_zero : HasDerivAt (fun t => fderiv ℝ T (γ t) v) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Vec m)).congr_of_eventuallyEq hg_ev_zero
  exact hd_g.unique hd_zero

private lemma fderiv_T_vertical_zero {d k n m : ℕ}
    (T : MultiCoord d k n → Vec m)
    (hT_cd : ContDiffAt ℝ 2 T 0) (hT_zero : ∀ᶠ u in 𝓝 (0 : Vec n), T (0, 0, u) = 0)
    (y : Vec n) :
    fderiv ℝ T 0 (0, 0, y) = 0 := by
  have hT_diff : DifferentiableAt ℝ T 0 := hT_cd.differentiableAt (by decide)
  have hψ : HasDerivAt (fun t : ℝ => ((0 : Vec d), (0 : Vec k), t • y)) (0, 0, y) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => t • y) y 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const y
    exact (hasDerivAt_const (0 : ℝ) (0 : Vec d)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : Vec k)).prodMk h2)
  have hd_lhs : HasDerivAt (fun t : ℝ => T (0, 0, t • y)) (fderiv ℝ T 0 (0, 0, y)) 0 := by
    have h0 : ((0 : Vec d), (0 : Vec k), (0 : ℝ) • y) = 0 := by simp
    have hTd0 : DifferentiableAt ℝ T (0, 0, (0 : ℝ) • y) := by rwa [h0]
    have hc : HasDerivAt (fun t : ℝ => T (0, 0, t • y))
        (fderiv ℝ T (0, 0, (0 : ℝ) • y) (0, 0, y)) 0 :=
      hTd0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ
    rwa [h0] at hc
  have hcont_t : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun t : ℝ => t • y) 0 :=
      continuousAt_id.smul continuousAt_const
    simpa [ContinuousAt] using h1
  have ht_ev : (fun t : ℝ => T (0, 0, t • y)) =ᶠ[𝓝 (0 : ℝ)] 0 := hcont_t.eventually hT_zero
  have hd_rhs : HasDerivAt (fun t : ℝ => T (0, 0, t • y)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Vec m)).congr_of_eventuallyEq ht_ev
  exact hd_lhs.unique hd_rhs

private lemma extract_freq {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ᶠ j in atTop, N ≤ j ∧ P j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ q : ℕ, P (φ q) := by
  classical
  let step : ℕ → ℕ := fun k => Classical.choose (frequently_atTop.mp (h k) k)
  have hstep : ∀ k, k ≤ step k ∧ (k ≤ step k ∧ P (step k)) := fun k =>
    Classical.choose_spec (frequently_atTop.mp (h k) k)
  let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step (prev + 1))
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun q => ?_
    exact (hstep (φ q + 1)).1
  have hφ_P : ∀ q : ℕ, P (φ q) := by
    intro q
    cases q with
    | zero => exact (hstep 0).2.2
    | succ k => exact (hstep (φ k + 1)).2.2
  exact ⟨φ, hφ_strict, hφ_P⟩

private lemma tendsto_clm_apply_seq {E' F' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {L_seq : ℕ → (E' →L[ℝ] F')} {L₀ : E' →L[ℝ] F'}
    {u_seq : ℕ → E'} {u₀ : E'}
    (hL : Tendsto L_seq atTop (𝓝 L₀)) (hu : Tendsto u_seq atTop (𝓝 u₀)) :
    Tendsto (fun q => L_seq q (u_seq q)) atTop (𝓝 (L₀ u₀)) := by
  have hclm : Continuous (fun p : (E' →L[ℝ] F') × E' => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hpair : Tendsto (fun q => (L_seq q, u_seq q)) atTop (𝓝 (L₀, u₀)) := by
    rw [nhds_prod_eq]
    exact hL.prodMk hu
  exact (hclm.tendsto (L₀, u₀)).comp hpair

private lemma tendsto_hessAt_fn {E' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F_seq : ℕ → E' → ℝ} {f₀ : E' → ℝ}
    {z_seq : ℕ → E'} {z₀ : E'}
    {u_seq : ℕ → E'} {u₀ : E'}
    (hf : Tendsto (fun q => fderiv ℝ (fderiv ℝ (F_seq q)) (z_seq q)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f₀) z₀)))
    (hu : Tendsto u_seq atTop (𝓝 u₀)) :
    Tendsto (fun q => hessAt (F_seq q) (z_seq q) (u_seq q)) atTop (𝓝 (hessAt f₀ z₀ u₀)) :=
  tendsto_clm_apply_seq (tendsto_clm_apply_seq hf hu) hu

end M514Work
open M514Work

theorem verifiedM514 (hM508 : M508) (hM513 : M513) : M514 := by
  intro d k n m D b T P p hreg F x y hx hy hstat
  have hreg' := hreg
  obtain ⟨hb_top, hD_reg, hT_cd, hT_zero, hT_inj, hp_cd, _, hp_hess,
    ⟨rP, hrP_pos, hP_cd⟩, hP_lim⟩ := hreg
  -- Obtain uniform radius around 0 where T and P j are C^2, T(0,0,y)=0, and T is Lipschitz
  obtain ⟨uT, huT, hcdT⟩ := hT_cd.contDiffOn (m := 2) le_rfl (by decide)
  obtain ⟨rT, hrT_pos, hrT_sub⟩ := Metric.mem_nhds_iff.mp huT
  have hcdT_ball : ContDiffOn ℝ 2 T (Metric.ball 0 rT) := hcdT.mono hrT_sub
  have hT_diff_ball : ∀ q ∈ Metric.ball (0 : MultiCoord d k n) rT, DifferentiableAt ℝ T q :=
    fun q hq =>
      (hcdT_ball.differentiableOn (by decide) q hq).differentiableAt
        (Metric.isOpen_ball.mem_nhds hq)
  have hfT_cd : ContDiffOn ℝ 1 (fderiv ℝ T) (Metric.ball 0 rT) :=
    (hcdT_ball.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
      fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
  have hfT_cont0 : ContinuousAt (fderiv ℝ T) 0 :=
    hfT_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrT_pos))
  obtain ⟨rT₀, hrT₀_pos, hrT₀_ball⟩ := Metric.mem_nhds_iff.mp hT_zero
  have hfT_bd_ev : ∀ᶠ q in 𝓝 (0 : MultiCoord d k n), ‖fderiv ℝ T q‖ < ‖fderiv ℝ T 0‖ + 1 :=
    (hfT_cont0.norm).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨rT₁, hrT₁_pos, hrT₁_ball⟩ := Metric.mem_nhds_iff.mp hfT_bd_ev
  let r₀ := min (min rT rT₀) (min rT₁ rP)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hrT_pos hrT₀_pos) (lt_min hrT₁_pos hrP_pos)
  have hr₀_rT : r₀ ≤ rT := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_rT₀ : r₀ ≤ rT₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_rT₁ : r₀ ≤ rT₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_rP : r₀ ≤ rP := (min_le_right _ _).trans (min_le_right _ _)
  have hT_cd_r₀ : ContDiffOn ℝ 2 T (Metric.ball 0 r₀) :=
    hcdT_ball.mono (Metric.ball_subset_ball hr₀_rT)
  have hP_cd_r₀ : ∀ j, ContDiffOn ℝ 2 (P j) (Metric.ball 0 r₀) := fun j =>
    (hP_cd j).mono (Metric.ball_subset_ball hr₀_rP)
  have hT_lip : ∀ z ∈ Metric.ball (0 : MultiCoord d k n) r₀,
      ‖T z‖ ≤ (‖fderiv ℝ T 0‖ + 1) * (‖z.1‖ + ‖z.2.1‖) := by
    intro z hz
    have hz_norm : ‖z‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h00z_norm : ‖((0 : Vec d), (0 : Vec k), z.2.2)‖ < r₀ := by
      rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_right (norm_nonneg _),
        max_eq_right (norm_nonneg _)]
      have hle2 : ‖z.2.2‖ ≤ ‖z.2‖ := by
        rw [Prod.norm_def]
        exact le_max_right _ _
      have hle : ‖z.2.2‖ ≤ ‖z‖ := hle2.trans (by rw [Prod.norm_def]; exact le_max_right _ _)
      exact hle.trans_lt hz_norm
    have h00z_ball : ((0 : Vec d), (0 : Vec k), z.2.2) ∈ Metric.ball (0 : MultiCoord d k n) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using h00z_norm
    have hz22_rT₀ : z.2.2 ∈ Metric.ball (0 : Vec n) rT₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      have h00 : ‖((0 : Vec d), (0 : Vec k), z.2.2)‖ = ‖z.2.2‖ := by
        rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_right (norm_nonneg _),
          max_eq_right (norm_nonneg _)]
      rw [h00] at h00z_norm
      exact h00z_norm.trans_le hr₀_rT₀
    have hT00z : T (0, 0, z.2.2) = 0 := hrT₀_ball hz22_rT₀
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => hT_diff_ball q (Metric.ball_subset_ball hr₀_rT hq))
      (fun q hq => (hrT₁_ball (Metric.ball_subset_ball hr₀_rT₁ hq)).le)
      (convex_ball (0 : MultiCoord d k n) r₀) h00z_ball hz
    rw [hT00z, sub_zero] at hmvt
    have hnorm_sub : ‖z - (0, 0, z.2.2)‖ ≤ ‖z.1‖ + ‖z.2.1‖ := by
      have hfst : ‖(z - (0, 0, z.2.2)).1‖ = ‖z.1‖ := by simp
      have hsnd : ‖(z - (0, 0, z.2.2)).2‖ = ‖z.2.1‖ := by
        rw [Prod.norm_def]; simp
      rw [Prod.norm_def, hfst, hsnd]
      exact max_le (le_add_of_le_of_nonneg le_rfl (norm_nonneg _))
        (le_add_of_nonneg_of_le (norm_nonneg _) le_rfl)
    exact hmvt.trans (mul_le_mul_of_nonneg_left hnorm_sub
      (add_nonneg (norm_nonneg (fderiv ℝ T 0)) zero_le_one))
  -- Use M513 on x and y
  obtain ⟨Cx, hCx⟩ := hM513 d k n m D b T P p hreg' x hx (fun j => (hstat j).1)
  obtain ⟨Cy, hCy⟩ := hM513 d k n m D b T P p hreg' y hy (fun j => (hstat j).2)
  let Cxy := max Cx Cy
  -- Show uniform Hessian positivity on the segment [(x j), (y j)] eventually
  have hunif_hess : ∀ᶠ j in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ v : MultiCoord d k n, v ≠ 0 → 0 < hessAt (F j) ((1 - t) • x j + t • y j) v := by
    by_contra hnot
    have hfreq_raw : ∃ᶠ j in atTop, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ v : MultiCoord d k n, v ≠ 0 ∧ hessAt (F j) ((1 - t) • x j + t • y j) v ≤ 0 := by
      rw [Filter.not_eventually] at hnot
      refine hnot.mono fun j hj => ?_
      push Not at hj
      exact hj
    have hfreq : ∀ N : ℕ, ∃ᶠ j in atTop, N ≤ j ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ v : MultiCoord d k n, v ≠ 0 ∧ hessAt (F j) ((1 - t) • x j + t • y j) v ≤ 0 :=
      fun N => (hfreq_raw.and_eventually (eventually_ge_atTop N)).mono fun j ⟨hj1, hj2⟩ =>
        ⟨hj2, hj1⟩
    obtain ⟨φ, hφ, hφ_prop⟩ := extract_freq hfreq
    let tq : ℕ → ℝ := fun q => Classical.choose (hφ_prop q)
    have htq_mem : ∀ q, tq q ∈ Set.Icc (0 : ℝ) 1 := fun q =>
      (Classical.choose_spec (hφ_prop q)).1
    let vq : ℕ → MultiCoord d k n := fun q =>
      Classical.choose (Classical.choose_spec (hφ_prop q)).2
    have hvq_ne : ∀ q, vq q ≠ 0 := fun q =>
      (Classical.choose_spec (Classical.choose_spec (hφ_prop q)).2).1
    have hvq_hess : ∀ q,
        hessAt (F (φ q)) ((1 - tq q) • x (φ q) + tq q • y (φ q)) (vq q) ≤ 0 := fun q =>
      (Classical.choose_spec (Classical.choose_spec (hφ_prop q)).2).2
    let e : Vec (d + k + n) ≃L[ℝ] MultiCoord d k n := coordEquiv d k n
    let uq : ℕ → Vec (d + k + n) := fun q => (‖e.symm (vq q)‖)⁻¹ • e.symm (vq q)
    have huq_norm : ∀ q, ‖uq q‖ = 1 := fun q => by
      have hne : e.symm (vq q) ≠ 0 := fun hz => hvq_ne q (by
        have := congrArg e hz
        simpa [e] using this)
      have hpos : 0 < ‖e.symm (vq q)‖ := norm_pos_iff.mpr hne
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    let zq : ℕ → MultiCoord d k n := fun q => (1 - tq q) • x (φ q) + tq q • y (φ q)
    have huq_hess : ∀ q, hessAt (F (φ q)) (zq q) (e (uq q)) ≤ 0 := fun q => by
      let r := (‖e.symm (vq q)‖)⁻¹
      have heu : e (uq q) = r • vq q := by
        change e (r • e.symm (vq q)) = r • vq q
        rw [map_smul, e.apply_symm_apply]
      rw [heu]
      have hscale : hessAt (F (φ q)) (zq q) (r • vq q) =
          r * (r * hessAt (F (φ q)) (zq q) (vq q)) := by
        unfold hessAt
        rw [map_smul, map_smul]
        rfl
      rw [hscale]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hvq_hess q))
    have hzq_lim : Tendsto zq atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hxφ : Tendsto (fun q => x (φ q)) atTop (𝓝 0) := hx.comp hφ.tendsto_atTop
      have hyφ : Tendsto (fun q => y (φ q)) atTop (𝓝 0) := hy.comp hφ.tendsto_atTop
      have hx_ev : ∀ᶠ q in atTop, ‖x (φ q)‖ < ε / 2 :=
        (hxφ.norm).eventually (gt_mem_nhds (by simp; linarith))
      have hy_ev : ∀ᶠ q in atTop, ‖y (φ q)‖ < ε / 2 :=
        (hyφ.norm).eventually (gt_mem_nhds (by simp; linarith))
      filter_upwards [hx_ev, hy_ev] with q hxq hyq
      rw [dist_zero_right]
      have ht0 : 0 ≤ tq q := (htq_mem q).1
      have ht1 : 0 ≤ 1 - tq q := sub_nonneg.mpr (htq_mem q).2
      calc ‖(1 - tq q) • x (φ q) + tq q • y (φ q)‖
          ≤ ‖(1 - tq q) • x (φ q)‖ + ‖tq q • y (φ q)‖ := norm_add_le _ _
        _ = (1 - tq q) * ‖x (φ q)‖ + tq q * ‖y (φ q)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ ≤ 1 * ‖x (φ q)‖ + 1 * ‖y (φ q)‖ := by
            gcongr
            · linarith
            · exact (htq_mem q).2
        _ < ε := by linarith
    -- Bound b(φ q) * T(zq q) on closedBall
    let C_bd := (‖fderiv ℝ T 0‖ + 1) * max 0 Cxy
    have hC_bd_nonneg : 0 ≤ C_bd :=
      mul_nonneg (add_nonneg (norm_nonneg (fderiv ℝ T 0)) zero_le_one) (le_max_left 0 Cxy)
    let cq : ℕ → Vec m := fun q => fun ℓ => b (φ q) * T (zq q) ℓ
    have hcq_bd : ∀ᶠ q in atTop, ‖cq q‖ ≤ C_bd := by
      have hbx : ∀ᶠ q in atTop, b (φ q) * (‖(x (φ q)).1‖ + ‖(x (φ q)).2.1‖) ≤ Cx :=
        hφ.tendsto_atTop.eventually hCx
      have hby : ∀ᶠ q in atTop, b (φ q) * (‖(y (φ q)).1‖ + ‖(y (φ q)).2.1‖) ≤ Cy :=
        hφ.tendsto_atTop.eventually hCy
      have hb_pos : ∀ᶠ q in atTop, 0 < b (φ q) :=
        (tendsto_atTop.mp (hb_top.comp hφ.tendsto_atTop)) 1 |>.mono fun q h => by
          change 1 ≤ b (φ q) at h
          linarith
      have hz_ball : ∀ᶠ q in atTop, zq q ∈ Metric.ball (0 : MultiCoord d k n) r₀ :=
        hzq_lim.eventually (Metric.ball_mem_nhds 0 hr₀_pos)
      filter_upwards [hbx, hby, hb_pos, hz_ball] with q hqx hqy hbq hzq_b
      have ht0 : 0 ≤ tq q := (htq_mem q).1
      have ht1 : 0 ≤ 1 - tq q := sub_nonneg.mpr (htq_mem q).2
      have hnorm1 : ‖(zq q).1‖ ≤ (1 - tq q) * ‖(x (φ q)).1‖ + tq q * ‖(y (φ q)).1‖ := by
        calc ‖(1 - tq q) • (x (φ q)).1 + tq q • (y (φ q)).1‖
            ≤ ‖(1 - tq q) • (x (φ q)).1‖ + ‖tq q • (y (φ q)).1‖ := norm_add_le _ _
          _ = (1 - tq q) * ‖(x (φ q)).1‖ + tq q * ‖(y (φ q)).1‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg ht1, abs_of_nonneg ht0]
      have hnorm2 : ‖(zq q).2.1‖ ≤ (1 - tq q) * ‖(x (φ q)).2.1‖ + tq q * ‖(y (φ q)).2.1‖ := by
        calc ‖(1 - tq q) • (x (φ q)).2.1 + tq q • (y (φ q)).2.1‖
            ≤ ‖(1 - tq q) • (x (φ q)).2.1‖ + ‖tq q • (y (φ q)).2.1‖ := norm_add_le _ _
          _ = (1 - tq q) * ‖(x (φ q)).2.1‖ + tq q * ‖(y (φ q)).2.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg ht1, abs_of_nonneg ht0]
      have hb_norm : b (φ q) * (‖(zq q).1‖ + ‖(zq q).2.1‖) ≤ max 0 Cxy := by
        calc b (φ q) * (‖(zq q).1‖ + ‖(zq q).2.1‖)
            ≤ b (φ q) * ((1 - tq q) * (‖(x (φ q)).1‖ + ‖(x (φ q)).2.1‖) +
                tq q * (‖(y (φ q)).1‖ + ‖(y (φ q)).2.1‖)) := by
              have hsum12 : ‖(zq q).1‖ + ‖(zq q).2.1‖ ≤
                  (1 - tq q) * (‖(x (φ q)).1‖ + ‖(x (φ q)).2.1‖) +
                    tq q * (‖(y (φ q)).1‖ + ‖(y (φ q)).2.1‖) := by
                have := add_le_add hnorm1 hnorm2
                linarith
              exact mul_le_mul_of_nonneg_left hsum12 hbq.le
          _ = (1 - tq q) * (b (φ q) * (‖(x (φ q)).1‖ + ‖(x (φ q)).2.1‖)) +
                tq q * (b (φ q) * (‖(y (φ q)).1‖ + ‖(y (φ q)).2.1‖)) := by ring
          _ ≤ (1 - tq q) * Cx + tq q * Cy := by gcongr
          _ ≤ (1 - tq q) * max 0 Cxy + tq q * max 0 Cxy := by
              gcongr
              · exact le_trans (le_max_left Cx Cy) (le_max_right 0 Cxy)
              · exact le_trans (le_max_right Cx Cy) (le_max_right 0 Cxy)
          _ = max 0 Cxy := by ring
      have hTz := hT_lip (zq q) hzq_b
      have hcq_eq : cq q = b (φ q) • T (zq q) := rfl
      rw [hcq_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hbq]
      calc b (φ q) * ‖T (zq q)‖
          ≤ b (φ q) * ((‖fderiv ℝ T 0‖ + 1) * (‖(zq q).1‖ + ‖(zq q).2.1‖)) := by gcongr
        _ = (‖fderiv ℝ T 0‖ + 1) * (b (φ q) * (‖(zq q).1‖ + ‖(zq q).2.1‖)) := by ring
        _ ≤ (‖fderiv ℝ T 0‖ + 1) * max 0 Cxy := by gcongr
    let cq' : ℕ → Vec m := fun q => if ‖cq q‖ ≤ C_bd then cq q else 0
    have hcq'_ball : ∀ q : ℕ, cq' q ∈ Metric.closedBall (0 : Vec m) C_bd := by
      intro q
      dsimp only [cq']
      split_ifs with hq
      · simpa [Metric.mem_closedBall, dist_zero_right] using hq
      · simpa [Metric.mem_closedBall, dist_zero_right] using hC_bd_nonneg
    obtain ⟨c₀, _, ψ, hψ, hc'_lim⟩ :=
      (isCompact_closedBall (0 : Vec m) C_bd).tendsto_subseq hcq'_ball
    have hc_lim : Tendsto (fun q => cq (ψ q)) atTop (𝓝 c₀) := by
      refine hc'_lim.congr' ?_
      filter_upwards [hψ.tendsto_atTop.eventually hcq_bd] with q hq
      dsimp only [Function.comp_apply, cq']
      split_ifs
      rfl
    let σ : ℕ → ℕ := φ ∘ ψ
    have hσ : StrictMono σ := hφ.comp hψ
    classical
    -- Build full sequence z_full matching zq (ψ q) at σ q to apply hP_lim
    let t_full : ℕ → ℝ := fun j =>
      if h : ∃ q, σ q = j then tq (ψ (Classical.choose h)) else 0
    have ht_full_σ : ∀ q, t_full (σ q) = tq (ψ q) := fun q => by
      have hex : ∃ q', σ q' = σ q := ⟨q, rfl⟩
      dsimp only [t_full]
      split_ifs
      exact congrArg (fun q' => tq (ψ q')) (hσ.injective (Classical.choose_spec ‹_›))
    have ht_full_mem : ∀ j, t_full j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
      dsimp only [t_full]
      split_ifs with h
      · exact htq_mem (ψ (Classical.choose h))
      · exact ⟨le_rfl, zero_le_one⟩
    let z_full : ℕ → MultiCoord d k n := fun j => (1 - t_full j) • x j + t_full j • y j
    have hz_full_lim : Tendsto z_full atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hx_ev : ∀ᶠ j in atTop, ‖x j‖ < ε / 2 :=
        hx.norm.eventually (gt_mem_nhds (by simp; linarith))
      have hy_ev : ∀ᶠ j in atTop, ‖y j‖ < ε / 2 :=
        hy.norm.eventually (gt_mem_nhds (by simp; linarith))
      filter_upwards [hx_ev, hy_ev] with j hxj hyj
      rw [dist_zero_right]
      have ht0 : 0 ≤ t_full j := (ht_full_mem j).1
      have ht1 : 0 ≤ 1 - t_full j := sub_nonneg.mpr (ht_full_mem j).2
      calc ‖(1 - t_full j) • x j + t_full j • y j‖
          ≤ ‖(1 - t_full j) • x j‖ + ‖t_full j • y j‖ := norm_add_le _ _
        _ = (1 - t_full j) * ‖x j‖ + t_full j * ‖y j‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ ≤ 1 * ‖x j‖ + 1 * ‖y j‖ := by
            gcongr
            · linarith
            · exact (ht_full_mem j).2
        _ < ε := by linarith
    have hf2P_lim : Tendsto (fun q => fderiv ℝ (fderiv ℝ (P (σ q))) (zq (ψ q))) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ p) 0)) := by
      have hfull := (hP_lim z_full hz_full_lim).2.comp hσ.tendsto_atTop
      refine hfull.congr' (Eventually.of_forall fun q => ?_)
      change fderiv ℝ (fderiv ℝ (P (σ q))) ((1 - t_full (σ q)) • x (σ q) + t_full (σ q) • y (σ q)) =
        fderiv ℝ (fderiv ℝ (P (σ q))) (zq (ψ q))
      rw [ht_full_σ q]
      rfl
    have hf2T_cont0 : ContinuousAt (fderiv ℝ (fderiv ℝ T)) 0 := by
      have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ T) (Metric.ball 0 rT) :=
        (hcdT_ball.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
          fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
      have hcd0 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ T)) (Metric.ball 0 rT) :=
        (hcd1.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
          fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
      exact hcd0.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrT_pos))
    -- Apply M508 along σ
    let A : ℕ → Vec (d + k + n) → ℝ := fun q w =>
      (∑ ℓ : Fin m, cq (ψ q) ℓ * fderiv ℝ (fderiv ℝ T) (zq (ψ q)) (e w) (e w) ℓ) +
        hessAt (P (σ q)) (zq (ψ q)) (e w)
    let J : ℕ → Vec (d + k + n) → Vec (d + m) := fun q w =>
      Fin.addCases (motive := fun _ => ℝ) (e w).1 (fderiv ℝ T (zq (ψ q)) (e w))
    let a : Vec (d + k + n) → ℝ := fun w =>
      (∑ ℓ : Fin m, c₀ ℓ * fderiv ℝ (fderiv ℝ T) 0 (e w) (e w) ℓ) + hessAt p 0 (e w)
    let j_lim : Vec (d + k + n) → Vec (d + m) := fun w =>
      Fin.addCases (motive := fun _ => ℝ) (e w).1 (fderiv ℝ T 0 (e w))
    have hM508_res := hM508 (d + k + n) (d + m) A J a j_lim (fun q => b (σ q))
      (hb_top.comp hσ.tendsto_atTop)
      (by
        intro v w hv
        have he_v : Tendsto (fun q => e (v q)) atTop (𝓝 (e w)) :=
          (e.continuous.tendsto w).comp hv
        have hz_lim' : Tendsto (fun q => zq (ψ q)) atTop (𝓝 0) :=
          hzq_lim.comp hψ.tendsto_atTop
        have hf2T_lim : Tendsto (fun q => fderiv ℝ (fderiv ℝ T) (zq (ψ q))) atTop
            (𝓝 (fderiv ℝ (fderiv ℝ T) 0)) := hf2T_cont0.tendsto.comp hz_lim'
        have hf2T_eval : Tendsto
            (fun q => fderiv ℝ (fderiv ℝ T) (zq (ψ q)) (e (v q)) (e (v q))) atTop
            (𝓝 (fderiv ℝ (fderiv ℝ T) 0 (e w) (e w))) :=
          tendsto_clm_apply_seq (tendsto_clm_apply_seq hf2T_lim he_v) he_v
        have hP_eval : Tendsto (fun q => hessAt (P (σ q)) (zq (ψ q)) (e (v q))) atTop
            (𝓝 (hessAt p 0 (e w))) :=
          tendsto_hessAt_fn hf2P_lim he_v
        constructor
        · dsimp only [A, a]
          have hsum_T : Tendsto
              (fun q => ∑ ℓ : Fin m, cq (ψ q) ℓ *
                fderiv ℝ (fderiv ℝ T) (zq (ψ q)) (e (v q)) (e (v q)) ℓ) atTop
              (𝓝 (∑ ℓ : Fin m, c₀ ℓ * fderiv ℝ (fderiv ℝ T) 0 (e w) (e w) ℓ)) := by
            refine tendsto_sum_fin _ _ fun ℓ => ?_
            have hcℓ : Tendsto (fun q => cq (ψ q) ℓ) atTop (𝓝 (c₀ ℓ)) :=
              (continuous_apply ℓ).tendsto c₀ |>.comp hc_lim
            have htℓ : Tendsto (fun q =>
                fderiv ℝ (fderiv ℝ T) (zq (ψ q)) (e (v q)) (e (v q)) ℓ) atTop
                (𝓝 (fderiv ℝ (fderiv ℝ T) 0 (e w) (e w) ℓ)) :=
              (continuous_apply ℓ).tendsto _ |>.comp hf2T_eval
            exact hcℓ.mul htℓ
          exact hsum_T.add hP_eval
        · rw [tendsto_pi_nhds]
          intro r
          refine Fin.addCases (motive := fun r =>
            Tendsto (fun q => J q (v q) r) atTop (𝓝 (j_lim w r)))
            (fun i => by
              dsimp only [J, j_lim]
              simp only [Fin.addCases_left]
              exact ((continuous_apply i).comp continuous_fst).tendsto (e w) |>.comp he_v)
            (fun ℓ => by
              dsimp only [J, j_lim]
              simp only [Fin.addCases_right]
              have hfT_lim : Tendsto (fun q => fderiv ℝ T (zq (ψ q))) atTop (𝓝 (fderiv ℝ T 0)) :=
                hfT_cont0.tendsto.comp hz_lim'
              have hfT_eval : Tendsto (fun q => fderiv ℝ T (zq (ψ q)) (e (v q))) atTop
                  (𝓝 (fderiv ℝ T 0 (e w))) :=
                tendsto_clm_apply_seq hfT_lim he_v
              exact (continuous_apply ℓ).tendsto _ |>.comp hfT_eval)
            r)
      (by
        intro w hw hjw
        have hw_ne : w ≠ 0 := fun hz => by
          rw [hz, norm_zero] at hw
          norm_num at hw
        have hew_ne : e w ≠ 0 := fun hz => hw_ne (by
          have := congrArg e.symm hz
          simpa [e] using this)
        have hew1 : (e w).1 = 0 := by
          funext i
          have hi := congrFun hjw (Fin.castAdd m i)
          simpa [j_lim] using hi
        have hewT : fderiv ℝ T 0 (e w) = 0 := by
          funext ℓ
          have hℓ := congrFun hjw (Fin.natAdd d ℓ)
          simpa [j_lim] using hℓ
        have hsplit : e w = ((0 : Vec d), (e w).2.1, (0 : Vec n)) +
            ((0 : Vec d), (0 : Vec k), (e w).2.2) := by
          apply Prod.ext
          · simp [hew1]
          · apply Prod.ext <;> simp
        have hewT_vert : fderiv ℝ T 0 (0, 0, (e w).2.2) = 0 :=
          fderiv_T_vertical_zero T hT_cd hT_zero (e w).2.2
        have hewT_mid : fderiv ℝ T 0 (0, (e w).2.1, 0) = 0 := by
          have := congrArg (fderiv ℝ T 0) hsplit
          rw [map_add, hewT, hewT_vert, add_zero] at this
          exact this.symm
        have hew21 : (e w).2.1 = 0 := hT_inj (e w).2.1 hewT_mid
        have hew_eq : e w = (0, 0, (e w).2.2) := by
          apply Prod.ext
          · exact hew1
          · apply Prod.ext
            · exact hew21
            · rfl
        have hew22_ne : (e w).2.2 ≠ 0 := fun hz => hew_ne (by
          rw [hew_eq, hz]
          rfl)
        have hf2_zero : fderiv ℝ (fderiv ℝ T) 0 (e w) (e w) = 0 := by
          rw [hew_eq]
          exact fderiv2_T_vertical_zero T hT_cd hT_zero (e w).2.2
        change (∑ ℓ : Fin m, c₀ ℓ * fderiv ℝ (fderiv ℝ T) 0 (e w) (e w) ℓ) + hessAt p 0 (e w) > 0
        rw [hf2_zero]
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        rw [hew_eq]
        exact hp_hess (e w).2.2 hew22_ne)
    have hD_ge_b : ∀ᶠ q in atTop, ∀ i : Fin d, b (σ q) ≤ D (σ q) i := by
      rw [Filter.eventually_all]
      intro i
      have hlim := (hD_reg i).2.comp hσ.tendsto_atTop
      have hlt1 : ∀ᶠ q in atTop, b (σ q) / D (σ q) i < 1 :=
        hlim.eventually (gt_mem_nhds zero_lt_one)
      refine hlt1.mono fun q hq => ?_
      have hDi : 0 < D (σ q) i := (hD_reg i).1 (σ q)
      exact ((div_lt_one hDi).mp hq).le
    have hb_pos_σ : ∀ᶠ q in atTop, 0 < b (σ q) :=
      (tendsto_atTop.mp (hb_top.comp hσ.tendsto_atTop)) 1 |>.mono fun _ h => by
        dsimp only [Function.comp_apply] at h
        linarith
    have hz_ball_σ : ∀ᶠ q in atTop, zq (ψ q) ∈ Metric.ball (0 : MultiCoord d k n) r₀ :=
      (hzq_lim.comp hψ.tendsto_atTop).eventually (Metric.ball_mem_nhds 0 hr₀_pos)
    obtain ⟨q, hpos_q, hD_q, hbq, hz_q⟩ :=
      (hM508_res.and (hD_ge_b.and (hb_pos_σ.and hz_ball_σ))).exists
    have hpos_uq := hpos_q (uq (ψ q)) (huq_norm (ψ q))
    have hhess_eq := hessAt_momentPenalty_eval (D (σ q)) (b (σ q)) T (P (σ q))
      hT_cd_r₀ (hP_cd_r₀ (σ q)) hz_q (e (uq (ψ q)))
    have hD_le : b (σ q) * ∑ i : Fin d, ((e (uq (ψ q))).1 i) ^ 2 ≤
        ∑ i : Fin d, D (σ q) i * ((e (uq (ψ q))).1 i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (hD_q i) (sq_nonneg _)
    have hJ_le : ‖J q (uq (ψ q))‖ ^ 2 ≤
        (∑ i : Fin d, ((e (uq (ψ q))).1 i) ^ 2) +
          (∑ ℓ : Fin m, (fderiv ℝ T (zq (ψ q)) (e (uq (ψ q))) ℓ) ^ 2) := by
      simpa [J, sum_sq_addCases] using norm_vec_sq_le_sum_sq (J q (uq (ψ q)))
    have hlt_hess : A q (uq (ψ q)) + b (σ q) * ‖J q (uq (ψ q))‖ ^ 2 ≤
        hessAt (F (σ q)) (zq (ψ q)) (e (uq (ψ q))) := by
      have h1 : A q (uq (ψ q)) + b (σ q) * ‖J q (uq (ψ q))‖ ^ 2 ≤
          A q (uq (ψ q)) + (b (σ q) * ∑ i : Fin d, ((e (uq (ψ q))).1 i) ^ 2 +
            b (σ q) * ∑ ℓ : Fin m, (fderiv ℝ T (zq (ψ q)) (e (uq (ψ q))) ℓ) ^ 2) := by
        have hmulJ := (mul_le_mul_of_nonneg_left hJ_le hbq.le).trans_eq (mul_add _ _ _)
        linarith
      have hA_eq : A q (uq (ψ q)) =
          (∑ ℓ : Fin m, b (σ q) * T (zq (ψ q)) ℓ *
            fderiv ℝ (fderiv ℝ T) (zq (ψ q)) (e (uq (ψ q))) (e (uq (ψ q))) ℓ) +
            hessAt (P (σ q)) (zq (ψ q)) (e (uq (ψ q))) := rfl
      rw [hhess_eq]
      linarith [h1, hD_le, hA_eq]
    exact (not_lt_of_ge (huq_hess (ψ q))) (hpos_uq.trans_le hlt_hess)
  -- Conclude uniqueness and strict Hessian positivity
  have hx_ball : ∀ᶠ j in atTop, x j ∈ Metric.ball (0 : MultiCoord d k n) r₀ :=
    hx.eventually (Metric.ball_mem_nhds 0 hr₀_pos)
  have hy_ball : ∀ᶠ j in atTop, y j ∈ Metric.ball (0 : MultiCoord d k n) r₀ :=
    hy.eventually (Metric.ball_mem_nhds 0 hr₀_pos)
  filter_upwards [hunif_hess, hx_ball, hy_ball] with j hj hxj hyj
  have hhess_x : ∀ v : MultiCoord d k n, v ≠ 0 → 0 < hessAt (F j) (x j) v := fun v hv => by
    have h0 := hj 0 ⟨le_rfl, zero_le_one⟩ v hv
    simpa using h0
  refine ⟨?_, hhess_x⟩
  by_contra hne
  let v := y j - x j
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hF_cd : ContDiffOn ℝ 2 (F j) (Metric.ball 0 r₀) :=
    momentPenalty_contDiffOn (D j) (b j) T (P j) hT_cd_r₀ (hP_cd_r₀ j)
  have hfF_cd : ContDiffOn ℝ 1 (fderiv ℝ (F j)) (Metric.ball 0 r₀) :=
    (hF_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
      fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
  let g : ℝ → ℝ := fun t => fderiv ℝ (F j) ((1 - t) • x j + t • y j) v
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • x j + t • y j ∈ Metric.ball (0 : MultiCoord d k n) r₀ := fun t ht =>
    (convex_ball (0 : MultiCoord d k n) r₀) hxj hyj (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hderiv_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (hessAt (F j) ((1 - t) • x j + t • y j) v) t := by
    intro t ht
    let γ : ℝ → MultiCoord d k n := fun s => (1 - s) • x j + s • y j
    have hγ : HasDerivAt γ v t := by
      have h1 : HasDerivAt (fun s : ℝ => x j + s • v) v t := by
        have hs : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
          (hasDerivAt_id' t).smul_const v
        rw [one_smul] at hs
        exact hs.const_add (x j)
      convert h1 using 1
      · funext s
        dsimp only [γ, v]
        module
    have hdiff_t : DifferentiableAt ℝ (fderiv ℝ (F j)) (γ t) :=
      (hfF_cd.differentiableOn (by decide) (γ t) (hseg_mem t ht)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hseg_mem t ht))
    have hc := hdiff_t.hasFDerivAt.comp_hasDerivAt t hγ
    simpa [g, γ, hessAt] using hc.clm_apply (hasDerivAt_const t v)
  have hcont : ContinuousOn g (Set.Icc 0 1) := fun t ht =>
    (hderiv_t t ht).continuousAt.continuousWithinAt
  have hg0 : g 0 = 0 := by
    simp [g, (hstat j).1]
  have hg1 : g 1 = 0 := by
    simp [g, (hstat j).2]
  obtain ⟨c, hc_mem, hc_zero⟩ := exists_hasDerivAt_eq_zero zero_lt_one hcont
    (hg0.trans hg1.symm) fun t ht => hderiv_t t ⟨ht.1.le, ht.2.le⟩
  have hc_pos := hj c ⟨hc_mem.1.le, hc_mem.2.le⟩ v hv_ne
  exact (ne_of_gt hc_pos) hc_zero

end Sphere.Proofs

