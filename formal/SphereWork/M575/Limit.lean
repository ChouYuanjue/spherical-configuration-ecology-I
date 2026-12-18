import SphereWork.M575.Heron

noncomputable section
namespace Sphere.Proofs.M575Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

abbrev small := 𝓝[>] (0:ℝ)

private lemma three_limit {A : ℝ → Vec 3} {z : ℝ}
    (hz : ∀ᶠ t in small, ∑ i, A t i = 0)
    (h₂ : Tendsto (fun t => A t 2) small (𝓝 z))
    (hr : Tendsto (fun t => radius (A t)) small (𝓝 (3/2 * z^2))) :
    Tendsto A small (𝓝 ![-z/2,-z/2,z]) := by
  have hd : Tendsto (fun t => A t 0 - A t 1) small (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have hs : Tendsto (fun t => (A t 0 - A t 1)^2) small (𝓝 0) := by
      have h := (hr.const_mul 2).sub ((h₂.pow 2).const_mul 3)
      rw [show (2:ℝ) * (3/2 * z^2) - 3 * z^2 = 0 by ring] at h
      exact h.congr' (hz.mono fun t ht => (pair_diff (A t) ht).symm)
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Function.comp_def] using hs.sqrt
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · change Tendsto (fun t => A t 0) small (𝓝 (-z/2))
    have h := (hd.sub h₂).div_const 2
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [hz] with t ht
    rw [Fin.sum_univ_three] at ht
    linarith
  · change Tendsto (fun t => A t 1) small (𝓝 (-z/2))
    have h := (h₂.neg.sub hd).div_const 2
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hz] with t ht
    rw [Fin.sum_univ_three] at ht
    linarith
  · exact h₂

private lemma zero_limit : Tendsto (fun t => t) small (𝓝 0) := nhdsWithin_le_nhds

variable {e : ℝ → ℝ} {P : ℝ → Points 8}
    (h : ∀ᶠ t in small, Estimates (P t) (e t) t)
include h

private lemma epsilon_zero : Tendsto e small (𝓝 0) :=
  tendsto_const_nhds.squeeze' zero_limit (h.mono fun _ ht => ht.ep.le)
    (h.mono fun _ ht => ht.et.le)

private lemma radius_limit :
    Tendsto (fun t => radius (scaledA (e t) (P t))) small (𝓝 6) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [h,zero_limit.eventually_lt_const hδ] with t ht lt
  rw [Real.dist_eq]
  exact ht.rad.trans lt

private def lower (u v w : ℝ) : ℝ :=
  2/9 * gain u v - 4/3 * slope u v + u * slope u v ^ 2 / 3 + (2 - u * slope u v) * w / 6

/-- The cubic estimate pins down the last (nonnegative) component by
squeezing it between six times the product divided by the squared norm,
and the Cauchy bound. -/
lemma limit_A (hm : M353) :
    Tendsto (fun t => scaledA (e t) (P t)) small (𝓝 ![-1,-1,2]) := by
  let A (t) := scaledA (e t) (P t)
  let R (t) := radius (A t)
  have hr : Tendsto R small (𝓝 6) := radius_limit h
  have lt : Tendsto (fun t => lower (e t) t (R t)) small (𝓝 2) := by
    have c : Continuous (fun p : ℝ × ℝ × ℝ => lower p.1 p.2.1 p.2.2) := by
      unfold lower gain slope step
      fun_prop
    have ht := (c.tendsto (0,0,6)).comp ((epsilon_zero h).prodMk_nhds (zero_limit.prodMk_nhds hr))
    have eq : lower 0 0 6 = 2 := by norm_num [lower,gain,slope,step]
    rw [← eq]
    exact ht
  have lo : Tendsto (fun t => 6 * lower (e t) t (R t) / R t) small (𝓝 2) := by
    have ht := (lt.const_mul 6).div hr (by norm_num)
    norm_num at ht
    exact ht
  have up : Tendsto (fun t => Real.sqrt (2 * R t / 3)) small (𝓝 2) := by
    have ht := ((hr.const_mul 2).div_const 3).sqrt
    have eq : Real.sqrt (2 * (6:ℝ) / 3) = 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [eq] at ht
    exact ht
  have last : Tendsto (fun t => A t 2) small (𝓝 2) := by
    refine lo.squeeze' up ?_ ?_
    · filter_upwards [h,hr.eventually_const_lt (by norm_num : (0:ℝ) < 6)] with t ht pos
      apply (div_le_iff₀ pos).mpr
      have ha : 0 ≤ A t 2 := by
        rw [show A t = scaledA (e t) (P t) from rfl,scaledA_val]
        exact div_nonneg ht.a ht.ep.le
      have le : lower (e t) t (R t) ≤ ∏ i, A t i := ht.prod_lower hm
      rw [mul_comm (A t 2)]
      exact (mul_le_mul_of_nonneg_left le (by norm_num)).trans (triple_prod_le _ ht.sumA ha)
    · filter_upwards [h] with t ht
      apply Real.le_sqrt_of_sq_le
      change (A t 2)^2 ≤ 2 * radius (A t) / 3
      linarith only [point_le (A t) ht.sumA 2]
  have res := three_limit (A := A) (h.mono fun _ ht => ht.sumA) last
    (by norm_num; exact hr)
  norm_num at res
  exact res

lemma limit_D (hm : M353) :
    Tendsto (fun t => scaledD (e t) (P t)) small (𝓝 ((2/Real.sqrt 3) • ![-1,-1,2])) := by
  let A (t) := scaledA (e t) (P t)
  let D (t) := scaledD (e t) (P t)
  let B (t) := baseSq (e t) t (A t)
  let b : Vec 3 := ![4/3,4/3,16/3]
  have hB : Tendsto B small (𝓝 b) := by
    have c : Continuous (fun p : ℝ × ℝ × Vec 3 => baseSq p.1 p.2.1 p.2.2) := by
      apply continuous_pi
      intro i
      unfold baseSq step
      fun_prop
    have ht := (c.tendsto (0,0,![-1,-1,2])).comp
      ((epsilon_zero h).prodMk_nhds (zero_limit.prodMk_nhds (limit_A h hm)))
    have eq : baseSq 0 0 ![-1,-1,2] = b := by
      funext i
      fin_cases i <;> norm_num [baseSq,step,b]
    rw [← eq]
    exact ht
  have hBi := tendsto_pi_nhds.mp hB
  have hpos : ∀ᶠ t in small, ∀ i, 1 ≤ B t i := by
    apply eventually_all.mpr
    intro i
    have lt : 1 < b i := by fin_cases i <;> norm_num [b]
    exact ((hBi i).eventually_const_lt lt).mono fun _ hlt => hlt.le
  have hz : Tendsto (fun t => heron (B t)) small (𝓝 0) := by
    have c : Continuous heron := by unfold heron; fun_prop
    have eq : heron b = 0 := by norm_num [heron,b]
    rw [← eq]
    exact (c.tendsto _).comp hB
  have sqs (i) : Tendsto (fun t => (D t i)^2) small (𝓝 (b i)) := by
    have hhi := (hBi i).sub (hz.div_const 2)
    rw [zero_div,sub_zero] at hhi
    have eq := (h.and hpos).mono (fun _ ht => ht.1.square_sandwich ht.2 i)
    exact (hBi i).squeeze' hhi (eq.mono fun _ ht => ht.1) (eq.mono fun _ ht => ht.2)
  have last : Tendsto (fun t => D t 2) small (𝓝 (4/Real.sqrt 3)) := by
    have eq : Real.sqrt (b 2) = 4 / Real.sqrt 3 := by
      change Real.sqrt (16/3) = _
      have rt : Real.sqrt 16 = 4 :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
      rw [Real.sqrt_div (by norm_num),rt]
    rw [← eq]
    refine (sqs 2).sqrt.congr' ?_
    filter_upwards [h] with t ht
    have hp : 0 ≤ D t 2 := by
      unfold D
      rw [scaledD_val]
      exact div_nonneg ht.d (Real.sqrt_nonneg _)
    exact Real.sqrt_sq hp
  have rad : Tendsto (fun t => radius (D t)) small (𝓝 (3/2 * (4/Real.sqrt 3)^2)) := by
    have eq : 3/2 * (4/Real.sqrt 3)^2 = b 0 + b 1 + b 2 := by
      norm_num [b,div_pow,Real.sq_sqrt]
    simp only [radius,Fin.sum_univ_three,eq]
    exact ((sqs 0).add (sqs 1)).add (sqs 2)
  have goal : (![-(4/Real.sqrt 3)/2,-(4/Real.sqrt 3)/2,4/Real.sqrt 3] : Vec 3) =
      (2/Real.sqrt 3) • ![-1,-1,2] := by
    funext i
    fin_cases i <;> simp <;> ring
  rw [← goal]
  exact three_limit (A := D) (h.mono fun _ ht => ht.sumD) last rad

omit h in
lemma uniform (hm : M353) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < η ∧ t < 1/100 ∧ ∀ Y ε, Estimates Y ε t →
      ‖scaledA ε Y - ![-1,-1,2]‖ < η ∧
      ‖scaledD ε Y - (2/Real.sqrt 3) • ![-1,-1,2]‖ < η := by
  by_contra hbad
  have bad (t : ℝ) (tp : 0 < t) (ts : t < η) (tt : t < 1/100) :
      ∃ Y ε, Estimates Y ε t ∧ ¬ (‖scaledA ε Y - ![-1,-1,2]‖ < η ∧
        ‖scaledD ε Y - (2/Real.sqrt 3) • ![-1,-1,2]‖ < η) := by
    by_contra! h'
    exact hbad ⟨t,tp,ts,tt,h'⟩
  choose! P e hp hn using bad
  have ht : ∀ᶠ t in small, 0 < t ∧ t < η ∧ t < 1/100 :=
    (show ∀ᶠ t in small, 0 < t from self_mem_nhdsWithin).and
      ((zero_limit.eventually_lt_const hη).and (zero_limit.eventually_lt_const (by norm_num)))
  have hall : ∀ᶠ t in small, Estimates (P t) (e t) t :=
    ht.mono fun t hh => hp t hh.1 hh.2.1 hh.2.2
  obtain ⟨t,⟨tp,ts,tt⟩,aa,dd⟩ := (ht.and
    ((Metric.tendsto_nhds.mp (limit_A hall hm) _ hη).and
     (Metric.tendsto_nhds.mp (limit_D hall hm) _ hη))).exists
  rw [dist_eq_norm] at aa dd
  exact hn t tp ts tt ⟨aa,dd⟩

end Sphere.Proofs.M575Work
