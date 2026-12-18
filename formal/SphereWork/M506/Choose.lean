import SphereTasks.Part5

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {ι : Type} {m : ℕ}

/-- Inductive form of the finite closed cover argument. A new branch
either wins on the current open set or loses strictly somewhere, in which
case the old winner persists on a smaller open set. Ties are retained. -/
private lemma least_open (F : ι → Vec m → ℝ) {U : Set (Vec m)} (ho : IsOpen U)
    (hu : U.Nonempty) (hc : ∀ w ∈ U, ∀ i, ContinuousAt (F i) w)
    (s : Finset ι) :
    s.Nonempty → ∃ i ∈ s, ∃ V : Set (Vec m), V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ w ∈ V, ∀ j ∈ s, F i w ≤ F j w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    intro _
    by_cases h : s.Nonempty
    · obtain ⟨j,hj,V,hV,hopen,hne,hmin⟩ := ih h
      by_cases hi : ∀ w ∈ V, F i w ≤ F j w
      · refine ⟨i,Finset.mem_insert_self _ _,V,hV,hopen,hne,?_⟩
        intro w hw a ha
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact le_rfl
        · exact (hi w hw).trans (hmin w hw a ha)
      push Not at hi
      obtain ⟨w,hw,hw'⟩ := hi
      have lt := (hc w (hV hw) j).eventually_lt (hc w (hV hw) i) hw'
      obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
        (lt.and (hopen.eventually_mem hw))
      refine ⟨j,Finset.mem_insert_of_mem hj,ball w d,fun _ hy => hV (hd' hy).2,
        isOpen_ball,⟨w,mem_ball_self hd⟩,?_⟩
      intro y hy a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact (hd' hy).1.le
      · exact hmin y (hd' hy).2 a ha
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨i,by simp,U,Subset.rfl,ho,hu,by simp⟩

/-- Select a centre strictly inside the positive orthant. The common
property and all branch comparisons then hold in a full neighbourhood. -/
theorem select [Finite ι] [Nonempty ι] (F : ι → Vec m → ℝ)
    {P : Vec m → Prop} (h : ∀ᶠ w in 𝓝 0, P w ∧ ∀ i, ContinuousAt (F i) w) :
    ∃ i w, ∀ᶠ z in 𝓝 w, P z ∧ (∀ j, 0 < z j) ∧ ∀ j, F i z ≤ F j z := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp h
  let U := ball (0:Vec m) d ∩ {w : Vec m | ∀ i, 0 < w i}
  have ho : IsOpen U := by
    apply isOpen_ball.inter
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hn : U.Nonempty := by
    refine ⟨fun _ => d/2,?_,fun _ => half_pos hd⟩
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (pi_norm_const_le (d/2))
      (by rw [Real.norm_eq_abs,abs_of_pos (half_pos hd)]; exact half_lt_self hd)
  obtain ⟨i,_,V,hV,hopen,⟨w,hw⟩,hmin⟩ :=
    least_open F ho hn (fun _ h => (hd' h.1).2) Finset.univ Finset.univ_nonempty
  refine ⟨i,w,?_⟩
  filter_upwards [hopen.mem_nhds hw] with z hz
  exact ⟨(hd' (hV hz).1).1,(hV hz).2,fun j => hmin z hz j (Finset.mem_univ j)⟩

end Sphere.Proofs.M506Work
