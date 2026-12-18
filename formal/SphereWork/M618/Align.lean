import SphereWork.M618.Geometry

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Set Real
open scoped Topology RealInnerProductSpace

lemma pole_norm : ‖pole‖ = 1 := by
  have e : ⟪pole,pole⟫ = 1 := by rw [dotCoordinates]; norm_num [pole,xyz]
  rw [real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg pole]

def orient (u : E) : O := (Submodule.span ℝ ({u+pole} : Set E)).reflection.trans H

lemma orient_eq {u : E} (hu : ‖u‖ = 1) : orient u u = pole := by
  have he := Submodule.reflection_sub (v := u) (w := -pole)
    (by rw [hu,norm_neg,pole_norm])
  rw [sub_neg_eq_add,Submodule.reflection_orthogonal_apply,neg_inj] at he
  change H ((Submodule.span ℝ ({u+pole} : Set E)).reflection u) = _
  rw [he]
  simp [H_apply,pole,xyz]

lemma orient_origin (x : E) : orient pole x = x := by
  have he : (Submodule.span ℝ ({pole+pole} : Set E)).reflection x = H x := by
    rw [Submodule.reflection_singleton_apply,H_axis,halfTurn,← two_smul ℝ pole,
      norm_smul,pole_norm,real_inner_smul_left,real_inner_comm pole x]
    norm_num
    module
  exact (congrArg H he).trans (H_twice x)

def alignedCopy (X : Points 7) := fun i => orient (X 2) (X i)

lemma align_tendsto : Tendsto alignedCopy (𝓝 bipyramid) (𝓝 bipyramid) := by
  have he : alignedCopy bipyramid = bipyramid := by
    funext i; simp [alignedCopy,B2,orient_origin]
  suffices ContinuousAt alignedCopy bipyramid from by simpa only [he] using this.tendsto
  rw [continuousAt_pi]
  intro i
  have hn : ‖bipyramid 2 + pole‖^2 ≠ 0 := by
    rw [B2,← two_smul ℝ pole,norm_smul,pole_norm]; norm_num
  change ContinuousAt (fun X : Points 7 =>
    H ((Submodule.span ℝ ({X 2+pole} : Set E)).reflection (X i))) bipyramid
  simp only [Submodule.reflection_singleton_apply]
  have hx : ContinuousAt (fun X : Points 7 => X 2 + pole) bipyramid :=
    (continuous_apply (2:Fin 7)).continuousAt.add continuousAt_const
  have hi : ContinuousAt (fun X : Points 7 => X i) bipyramid :=
    (continuous_apply i).continuousAt
  have hs := ((hx.inner hi).div (hx.norm.pow 2) hn).smul hx
  exact H.continuous.continuousAt.comp ((hs.const_smul (2:ℕ)).sub hi)

lemma near_flip (hc : Configuration bipyramid) :
    ∀ᶠ X in 𝓝 bipyramid, (∀ i, ∃ j, H (X i) = X j) → Aligned X := by
  have h (i j : Fin 7) : ∀ᶠ X in 𝓝 bipyramid, H (X i) = X j → flip7 i = j := by
    by_cases he : flip7 i = j
    · exact Eventually.of_forall fun _ _ => he
    · have ne : H (bipyramid i) ≠ bipyramid j := by rw [b_aligned i]; exact hc.1.ne he
      have h1 : ContinuousAt (fun X : Points 7 => H (X i)) bipyramid := (H.continuous.comp (continuous_apply i)).continuousAt
      have h2 : ContinuousAt (fun X : Points 7 => X j) bipyramid := (continuous_apply j).continuousAt
      exact ((h1.ne_iff_eventually_ne h2).mp ne).mono fun _ hn e => (hn e).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with X hx ha i
  obtain ⟨j,hj⟩ := ha i
  rw [hx i j hj,hj]

lemma no_antipode (i : Fin 7) : bipyramid i ≠ -pole := by
  intro h
  by_cases hp : i.val < 2
  · have he := congrArg (fun x : E => x 0) h
    fin_cases i <;> norm_num at hp <;> norm_num [bipyramid,pole,xyz] at he
  · have e : i = pentRingIndex (i.val-2) := by
      apply Fin.ext; change i.val = 2+(i.val-2)%5; omega
    generalize i.val-2 = k at e
    rw [e,ringPoint] at h
    have he : cos (θ k) = cos π := by
      simpa [pole,xyz] using congrArg (fun x : E => x 0) h
    obtain ⟨m,hm|hm⟩ := cos_eq_cos_iff.mp he
    · have a : (5:ℝ) = 10*m + 2*k := by
        apply mul_right_cancel₀ pi_ne_zero; unfold θ step at hm; linear_combination 5*hm
      have b : (5:ℤ) = 10*m + 2*k := by exact_mod_cast a
      omega
    · have a : (5:ℝ) = 10*m - 2*k := by
        apply mul_right_cancel₀ pi_ne_zero; unfold θ step at hm; linear_combination 5*hm
      have b : (5:ℤ) = 10*m - 2*k := by exact_mod_cast a
      omega

lemma exclude_poles (i : Fin 7) (hi : i.val < 2) :
    ∀ᶠ X in 𝓝 bipyramid, ¬ AtVertex X i := by
  have e : halfTurn (bipyramid i) (bipyramid 2) = -pole := by
    rw [B2]
    have hz : ⟪pole,bipyramid i⟫ = 0 := by
      fin_cases i <;> norm_num at hi <;> norm_num [dotCoordinates,bipyramid,pole,xyz]
    rw [halfTurn,hz]; simp
  have h (j : Fin 7) : ∀ᶠ X in 𝓝 bipyramid, halfTurn (X i) (X 2) ≠ X j := by
    have h1 : ContinuousAt (fun X : Points 7 => halfTurn (X i) (X 2)) bipyramid := by
      unfold halfTurn; fun_prop
    have h2 : ContinuousAt (fun X : Points 7 => X j) bipyramid := (continuous_apply j).continuousAt
    exact (h1.ne_iff_eventually_ne h2).mp (e ▸ (no_antipode j).symm)
  filter_upwards [eventually_all.mpr h] with X hx ha
  obtain ⟨k,hk⟩ := ha 2
  exact hx k hk

lemma action_config {X : Points 7} (hc : Configuration X) (Q : O) (τ : Equiv.Perm (Fin 7)) :
    Configuration (diagonalAction Q τ X) :=
  ⟨Q.injective.comp (hc.1.comp τ.injective),fun i => by simp [diagonalAction_apply,hc.2]⟩

def AlignedCover : Prop := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ X in 𝓝 bipyramid, Configuration X → Aligned X → Ready ε X

lemma vertex_near (hc : Configuration bipyramid) (ha : AlignedCover) {ε : ℝ} (he : 0 < ε)
    (i : Fin 7) : ∀ᶠ X in 𝓝 bipyramid, Configuration X → AtVertex X i → Ready ε X := by
  have base : ∀ᶠ X in 𝓝 bipyramid, Configuration X → AtVertex X 2 → Ready ε X := by
    filter_upwards [align_tendsto.eventually (ha ε he),align_tendsto.eventually (near_flip hc)]
      with X h1 h2 hx hv
    apply Ready.back (Q := orient (X 2)) (τ := Equiv.refl _)
    apply h1 (action_config hx (orient (X 2)) (Equiv.refl _))
    apply h2
    intro j
    obtain ⟨k,hk⟩ := hv j
    refine ⟨k,?_⟩
    unfold alignedCopy
    rw [H_axis,← hk]
    have e := orient_eq (hx.2 2)
    simp only [halfTurn,map_sub,map_smul,← (orient (X 2)).inner_map_map (X j) (X 2),e]
  have shift (a b : Fin 7) (h : spinIndex a = b)
      (h1 : ∀ᶠ X in 𝓝 bipyramid, Configuration X → AtVertex X a → Ready ε X) :
      ∀ᶠ X in 𝓝 bipyramid, Configuration X → AtVertex X b → Ready ε X := by
    have ht : Tendsto (diagonalAction spinIso spinIndex) (𝓝 bipyramid) (𝓝 bipyramid) := by
      have hh : ContinuousAt (diagonalAction spinIso spinIndex) bipyramid := by
        rw [continuousAt_pi]
        intro j; exact (spinIso.continuous.comp (continuous_apply (spinIndex j))).continuousAt
      simpa only [spinFix] using hh.tendsto
    filter_upwards [ht.eventually h1] with X hX hx hv
    exact Ready.back (hX (action_config hx _ _) (atVertex_action _ _ (h.symm ▸ hv)))
  have e6 := shift 2 6 rfl base
  have e5 := shift 6 5 rfl e6
  have e4 := shift 5 4 rfl e5
  have e3 := shift 4 3 rfl e4
  by_cases hi : i.val < 2
  · exact (exclude_poles i hi).mono fun _ h _ hv => (h hv).elim
  fin_cases i <;> first | exact base | exact e3 | exact e4 | exact e5 | exact e6 | contradiction

theorem slice_cover (hc : Configuration bipyramid) (ha : AlignedCover) : SliceCover := by
  intro ε he
  let s := {X : Points 7 | Configuration X → HasType X C2 [1,2,2,2] → Ready ε X}
  refine ⟨interior s,isOpen_interior,?_,fun _ h => interior_subset h⟩
  intro X hx
  obtain ⟨Q,τ,e⟩ := (shape_eq_iff bipyramid X).mp hx.symm
  have ht : Tendsto (diagonalAction Q τ) (𝓝 X) (𝓝 bipyramid) := by
    have h : ContinuousAt (diagonalAction Q τ) X := by
      rw [continuousAt_pi]; intro j; exact (Q.continuous.comp (continuous_apply (τ j))).continuousAt
    rw [show bipyramid = diagonalAction Q τ X from funext e]
    exact h.tendsto
  apply mem_interior_iff_mem_nhds.mpr
  have ev := ht.eventually (eventually_all.mpr (vertex_near hc ha he))
  refine mem_of_superset ev ?_
  intro Y hy hyc hyt
  obtain ⟨i,hi⟩ := type_vertex hyc hyt
  exact Ready.back (hy (τ.symm i) (action_config hyc _ _)
    (atVertex_action _ _ (by simpa using hi)))

end Sphere.Proofs.M618Work
