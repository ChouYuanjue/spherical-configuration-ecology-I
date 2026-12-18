import SphereWork.M618.Rotation

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Real Set
open scoped Topology RealInnerProductSpace

def gauge (t : ℝ) (Y : Points 7) := moment (coords (move t Y))

lemma gauge_cont {t : ℝ} {Y : Points 7} (h : Good (move t Y)) :
    ContinuousAt (fun p : ℝ × Points 7 => gauge p.1 p.2) (t,Y) := by
  let f := fun p : ℝ × Points 7 => move p.1 p.2
  have a : ContinuousAt f (t,Y) := move_cont.continuousAt
  have b : ContinuousAt coords (f (t,Y)) := coords_cont h
  have d : ContinuousAt (coords ∘ f) (t,Y) := b.comp a
  have e : ContinuousAt moment ((coords ∘ f) (t,Y)) := moment_cont.continuousAt
  exact e.comp d

/-- Rotate about the fixed axis. The two signs at the unperturbed
configuration persist nearby, and the whole interval stays in the chart. -/
theorem aligned_cover (hc : Configuration bipyramid) : AlignedCover := by
  intro ε he
  have ht : Tendsto (fun p : ℝ × Points 7 => move p.1 p.2)
      (𝓝 (0,bipyramid)) (𝓝 bipyramid) := by
    simpa only [move_zero] using (move_cont.tendsto (0,bipyramid))
  obtain ⟨δ,hd,hnear⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (near_coords hc ε he))
  let a := min (δ/2) (π/2)
  have hp : 0 < a := lt_min (by positivity) (by positivity)
  have ha : a < δ := (min_le_left _ _).trans_lt (by linarith)
  have hb : a < π := (min_le_right _ _).trans_lt (by linarith [pi_pos])
  have hband (Y : Points 7) (hy : dist Y bipyramid < δ)
      (t : ℝ) (h : t ∈ Icc (-a) a) :
      Good (move t Y) ∧ |coeff (coords (move t Y))| < ε ∧ ‖rest (coords (move t Y))‖ < ε := by
    apply @hnear (t,Y)
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by rw [dist_zero_right,Real.norm_eq_abs]; exact (abs_le.mpr h).trans_lt ha,hy⟩
  have hseg := hband bipyramid (by simpa using hd)
  have hab : -a ≤ a := by linarith
  have l := (hseg (-a) (left_mem_Icc.mpr hab)).1
  have r := (hseg a (right_mem_Icc.mpr hab)).1
  have hs := sin_pos_of_pos_of_lt_pi hp hb
  have hl : gauge (-a) bipyramid < 0 := by
    obtain ⟨s,hs',e⟩ := central_sign _ l
    unfold gauge; rw [e,sin_neg]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hs'
  have hr : 0 < gauge a bipyramid := by
    obtain ⟨s,hs',e⟩ := central_sign _ r
    unfold gauge; rw [e]; exact mul_pos hs hs'
  have cl : ContinuousAt (gauge (-a)) bipyramid :=
    (gauge_cont l).comp (continuousAt_const.prodMk continuousAt_id)
  have cr : ContinuousAt (gauge a) bipyramid :=
    (gauge_cont r).comp (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [Metric.ball_mem_nhds bipyramid hd,cl.eventually (gt_mem_nhds hl),
    cr.eventually (lt_mem_nhds hr)] with Y hy hyl hyr hcy hay
  have hcont : ContinuousOn (fun t => gauge t Y) (Icc (-a) a) := by
    intro t h
    have h' : ContinuousAt (fun s => gauge s Y) t :=
      (gauge_cont (hband Y hy t h).1).comp (f := fun s => (s,Y)) (continuousAt_id.prodMk continuousAt_const)
    exact h'.continuousWithinAt
  obtain ⟨t,ht',hz⟩ := intermediate_value_Icc hab hcont
    (show 0 ∈ Icc (gauge (-a) Y) (gauge a Y) from ⟨le_of_lt hyl,le_of_lt hyr⟩)
  obtain ⟨hg,h1,h2⟩ := hband Y hy t ht'
  apply Ready.back (Q := roll t) (τ := Equiv.refl _)
  exact aligned_ready hc ε (action_config hcy (roll t) (Equiv.refl _)) hg
    (move_aligned hay t) hz h1 h2

end Sphere.Proofs.M618Work
