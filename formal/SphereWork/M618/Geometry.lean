import SphereWork.M618.Recovery

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Set Real
open scoped Topology RealInnerProductSpace

def H : O := turnIsometry 0 (-1) (-1) (.inr rfl) (.inr rfl)
def pole : E := xyz 1 0 0

lemma H_apply (x : E) : H x = xyz (x 0) (-x 1) (-x 2) := by
  change turn 0 (-1) (-1) x = _
  simp [turn]

lemma H_twice (x : E) : H (H x) = x := by
  apply PiLp.ext
  intro i; fin_cases i <;> simp [H_apply,xyz]

lemma H_axis : (H : E → E) = halfTurn pole := by
  funext x; apply PiLp.ext; intro i
  fin_cases i <;> simp [H_apply,pole,halfTurn,dotCoordinates,xyz]; ring

lemma B2 : bipyramid 2 = pole := by
  change bipyramid (pentRingIndex 0) = _
  simp [ringPoint,θ,pole]

def Aligned (X : Points 7) : Prop := ∀ i, H (X i) = X (flip7 i)

lemma b_aligned : Aligned bipyramid := by
  have e (i j : ℕ) (h : i+j = 5) :
      H (bipyramid (pentRingIndex i)) = bipyramid (pentRingIndex j) := by
    have ht : θ j = 2*π-θ i := by
      have hn : (i:ℝ)+j = 5 := by exact_mod_cast h
      unfold θ step
      linear_combination (2*π/5)*hn
    rw [ringPoint,ringPoint,ht,H_apply]
    simp [xyz,sin_two_pi_sub,cos_two_pi_sub]
  intro i
  fin_cases i
  · change H (bipyramid 0) = bipyramid 1; norm_num [bipyramid,H_apply,xyz]
  · change H (bipyramid 1) = bipyramid 0; norm_num [bipyramid,H_apply,xyz]
  · change H (bipyramid 2) = bipyramid 2; simp [B2,H_apply,pole,xyz]
  · exact e 1 4 rfl
  · exact e 2 3 rfl
  · exact e 3 2 rfl
  · exact e 4 1 rfl

def Ready (ε : ℝ) (X : Points 7) : Prop :=
  ∃ r w, 0 ≤ r ∧ r < ε ∧ ‖w‖ < ε ∧ SlicePoint X r w

theorem Ready.back {X : Points 7} {ε : ℝ} {Q : O} {τ : Equiv.Perm (Fin 7)}
    (hr : Ready ε (diagonalAction Q τ X)) : Ready ε X := by
  obtain ⟨r,w,hr,he,hb,hw,F,U,h⟩ := hr
  let R := Q.trans (F.R.trans Q.symm)
  have hi (x : E) : R (R x) = x := by simp [R,F.invol]
  have ha (i) : R (X (τ (F.σ i))) = X (τ (F.σ (flip7 i))) := by
    have e := F.acts i
    simp only [diagonalAction_apply] at e
    simp [R,e]
  refine ⟨r,w,hr,he,hb,hw,⟨F.σ.trans τ,R,hi,ha⟩,U.trans Q.symm,?_⟩
  intro i
  have e := h i
  simp only [diagonalAction_apply] at e
  exact Q.eq_symm_apply.mpr e

def AtVertex (X : Points 7) (i : Fin 7) :=
  ∀ j, ∃ k, halfTurn (X i) (X j) = X k

lemma atVertex_action {X : Points 7} {i : Fin 7} (Q : O) (τ : Equiv.Perm (Fin 7))
    (h : AtVertex X (τ i)) : AtVertex (diagonalAction Q τ X) i := by
  intro j
  obtain ⟨k,hk⟩ := h (τ j)
  refine ⟨τ.symm k,?_⟩
  simp only [diagonalAction_apply,Equiv.apply_symm_apply,← hk,halfTurn,Q.inner_map_map,map_sub,map_smul]

lemma type_vertex {X : Points 7} (hc : Configuration X) (ht : HasType X C2 [1,2,2,2]) :
    ∃ i, AtVertex X i := by
  obtain ⟨⟨Q,hq⟩,p,hp,_⟩ := ht
  obtain ⟨⟨i,hi⟩,hs⟩ := hp 0
  let T := turnIsometry π 1 1 (.inl rfl) (.inl rfl)
  have hm : (T : E → E) ∈ FullGroup (fun j => Q (X j)) := by
    rw [hq]
    exact ⟨1,by funext x; norm_num; rfl⟩
  let U := Q.trans (T.trans Q.symm)
  have hu (j) : ∃ k, U (X j) = X k := by
    have he : T (Q (X j)) ∈ Set.range (fun j => Q (X j)) := by
      rw [← hm.2]; exact ⟨_,⟨j,rfl⟩,rfl⟩
    obtain ⟨k,hk⟩ := he
    exact ⟨k,Q.symm_apply_eq.mpr hk.symm⟩
  have te (x) : T x = xyz (-x 0) (-x 1) (x 2) := by
    change turn π 1 1 x = _
    simp [turn]
  have hui (x) : U (U x) = x := by
    have e (y) : T (T y) = y := by
      apply PiLp.ext; intro j; fin_cases j <;> simp [te,xyz]
    simp [U,e]
  have hu' : (U : E → E) ∈ FullGroup X := by
    refine ⟨⟨U,rfl⟩,Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      obtain ⟨k,hk⟩ := hu j
      exact ⟨k,hk.symm⟩
    · rintro _ ⟨j,rfl⟩
      obtain ⟨k,hk⟩ := hu j
      exact ⟨_,⟨k,rfl⟩,by rw [← hk,hui]⟩
  have hfix : U (X i) = X i := by
    rw [hi]
    obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp (show (orbit (FullGroup X) (p 0)).ncard = 1 from hs)
    have e : U (p 0) ∈ orbit (FullGroup X) (p 0) := ⟨_,hu',rfl⟩
    have d : p 0 ∈ orbit (FullGroup X) (p 0) :=
      ⟨id,⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩,Set.image_id _⟩,rfl⟩
    rw [hz,Set.mem_singleton_iff] at e d
    exact e.trans d.symm
  have he : T (Q (X i)) = Q (X i) := Q.symm_apply_eq.mp hfix
  rw [te] at he
  let u := Q (X i)
  have h0 : u 0 = 0 := by
    have : -u 0 = u 0 := congrArg (fun x : E => x 0) he
    linarith
  have h1 : u 1 = 0 := by
    have : -u 1 = u 1 := congrArg (fun x : E => x 1) he
    linarith
  have h2 : u 2 ^ 2 = 1 := by
    have h : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp [u,hc.2]
    rw [dotCoordinates] at h
    simpa [h0,h1,sq] using h
  refine ⟨i,fun j => ?_⟩
  obtain ⟨k,hk⟩ := hu j
  refine ⟨k,?_⟩
  rw [← hk]
  apply Q.injective
  rw [halfTurn,map_sub,map_smul,← Q.inner_map_map (X j) (X i)]
  change (2*⟪Q (X j),u⟫) • u - Q (X j) = Q (Q.symm (T (Q (X j))))
  rw [Q.apply_symm_apply,te]
  apply PiLp.ext; intro l
  fin_cases l <;> simp [dotCoordinates,h0,h1,xyz]
  linear_combination 2*Q (X j) 2*h2

end Sphere.Proofs.M618Work
