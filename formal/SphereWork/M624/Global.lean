import SphereWork.M624.Alignment
import SphereWork.M624.Positive
import SphereWork.M624.Normalize
import SphereWork.M624.Limits

/-!
# Uniform uniqueness for the critical potential

Any competing sequence must approach the bipyramid modulo congruence by M606
and nonnegativity of the added terms. Choose nearest representatives, then
normalize their displacements. The global Taylor lower bound, divided by
the fourth power of the scale, has a strictly positive limit on a subsequence.
-/

namespace Sphere.Proofs.M624
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology
noncomputable section

private theorem no_competitors (hm : M610) (hM : M621) (hp : Configuration bipyramid)
    {a b : ℝ} (ha : 0 < a) {L c : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hc : ∀ n, c n ∈ Icc a b) (hl : ∀ n, 0 < L n)
    (hb : ∀ n, 0 < balancePent (L n) (c n))
    (hd : ∀ n, criticalD (tunedPent (L n) (c n) 0) = 0)
    {Y : ℕ → V} (hy : ∀ n, Configuration (Y n))
    (hne : ∀ n, Y n - bipyramid ≠ 0)
    (hrot : ∀ n v, Rotational bipyramid v → bracket (Y n - bipyramid) v = 0)
    (hY : Tendsto Y atTop (𝓝 bipyramid))
    (hbad : ∀ n, Energy (dot (tunedPent (L n) (c n) 0)) (Y n) ≤
        Energy (dot (tunedPent (L n) (c n) 0)) bipyramid) : False := by
  let r := fun n => scale (Y n-bipyramid)
  let p := fun n => direction (Y n-bipyramid)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [Function.comp_def,r,scale_zero] using (scale_cont.tendsto _).comp
      (hY.sub (tendsto_const_nhds (x := bipyramid)))
  have hreg : ∀ n, regular (r n) (p n) :=
    fun n => direction_regular hp (hy n) (hne n) (hrot n)
  have hunit : ∀ n, p n ∈ Metric.sphere (0 : Direction) 1 := by
    intro n
    rw [Metric.mem_sphere,dist_zero_right]
    exact direction_unit (hne n)
  obtain ⟨x,hx,φ,hφ,ht⟩ := (isCompact_sphere (0 : Direction) 1).tendsto_subseq hunit
  have htop := hφ.tendsto_atTop
  obtain ⟨h₁,h₂,h₃⟩ := regular_limit (hr.comp htop) ht (fun n => hreg (φ n))
  have hn : x.1 = 0 → x.2 ≠ 0 := by
    intro h₄ h₅
    have he : x = 0 := Prod.ext h₄ h₅
    simp [he] at hx
  have hpos := fourth_positive hm hp h₁ h₂ h₃ hn
  have hlim := remainder_limit hM ha (hL.comp htop) (fun n => hc (φ n))
    (hr.comp htop) ((mode_cont.tendsto _).comp ht.fst_nhds) ht.snd_nhds (hY.comp htop)
  apply hpos.not_ge
  apply le_of_tendsto' hlim
  intro k
  let n := φ k
  have he : Y n = bipyramid + secant (r n) (criticalMode (p n).1) (p n).2 := by
    unfold p r
    rw [direction_eq (hne n),add_sub_cancel]
  have h := energy_bound (hl n) (ha.trans_le (hc n).1) (hb n) (hd n) hp (hy n) he
  exact nonpos_of_mul_nonpos_right (h.trans (sub_nonpos.mpr (hbad n)))
    (pow_pos (scale_pos (hne n)) _)

private theorem strict_minimum (h0 : UniqueMin invOne bipyramid) (hm : M610) (hM : M621)
    {a b : ℝ} (ha : 0 < a) :
    ∃ T : ℝ, ∀ L : ℝ, T < L → ∀ c ∈ Icc a b, ∀ X : V, Configuration X →
      shape X ≠ shape bipyramid →
      Energy (dot (tunedPent L c 0)) bipyramid < Energy (dot (tunedPent L c 0)) X := by
  by_contra! h
  obtain ⟨T,C,hT,hC,hlarge⟩ := hM
  choose L hL c hc X hx hne hbad using fun n : ℕ => h (max T (n:ℝ))
  have hl (n : ℕ) : T < L n := lt_of_le_of_lt (le_max_left _ _) (hL n)
  have hpos (n : ℕ) := hT.trans (hl n)
  have hcp (n : ℕ) := ha.trans_le (hc n).1
  have ht (n : ℕ) := (hlarge (L n) (hl n)).2 (c n) (hcp n)
  have hb (n : ℕ) := (ht n).1
  have hd (n : ℕ) : criticalD (tunedPent (L n) (c n) 0) = 0 := by
    rw [(ht n).2.2 0,zero_mul]
  have hlim : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop t)] with n hn
    exact (hn.trans (le_max_right _ _)).trans (hL n).le
  have hM' : M621 := ⟨T,C,hT,hC,hlarge⟩
  have he := base_limit hM' ha hlim hc
  choose Y hy hmin hrot using fun n => nearest_horizontal (X n)
  have hshape (n : ℕ) : shape (Y n) = shape (X n) := (shape_eq_iff _ _).mpr (hy n)
  have hY : Tendsto Y atTop (𝓝 bipyramid) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hgap⟩ := outer_gap h0 (ε/4) (by positivity)
    filter_upwards [he.eventually (gt_mem_nhds
      (lt_add_of_pos_right (Energy (dot invOne) bipyramid) hδ))] with n hn
    have hnear : dist (shape (X n)) (shape bipyramid) < ε/4 := by
      by_contra! hfar
      have hle := inv_le_energy (hpos n) (hcp n) (hb n) (X n)
      exact hn.not_ge ((hgap (X n) (hx n) hfar).trans (hle.trans (hbad n)))
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (sqdist_near (by positivity) hnear.le (hmin n)) (by linarith)
  refine no_competitors hm hM' h0.1.1 ha hlim hc hpos hb hd
    (fun n => aligned_cfg (hy n) (hx n)) ?_ hrot hY ?_
  · intro n heq
    exact hne n ((hshape n).symm.trans (congrArg shape (sub_eq_zero.mp heq)))
  · intro n
    rw [same_energy _ (hshape n)]
    exact hbad n

theorem uniform_unique (h0 : UniqueMin invOne bipyramid) (hm : M610) (hM : M621) :
    Sphere.Tasks.M624 := by
  intro a b ha _
  obtain ⟨T,hT⟩ := strict_minimum h0 hm hM (b := b) ha
  refine ⟨T,fun L hL c hc => ?_⟩
  have h := hT L hL c hc
  refine ⟨⟨h0.1.1,fun X hx => ?_⟩,fun X hx => ?_⟩
  · by_cases he : shape X = shape bipyramid
    · exact (same_energy _ he).ge
    · exact (h X hx he).le
  · by_contra he
    exact (h X hx.1 he).not_ge (hx.2 bipyramid h0.1.1)

end
end Sphere.Proofs.M624
