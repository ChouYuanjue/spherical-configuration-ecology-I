import SphereWork.M618.Gap
import SphereWork.M618.Transport
import SphereWork.M618.Distinct
import SphereWork.M618.Rank

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Set
open scoped Topology RealInnerProductSpace

lemma exists_reduced (h6 : M606) (h10 : M610) (h12 : M612) : ∃ W, Reduced W := by
  let f := fun p : Param => halfBranch p.1
  have h0 : f 0 = invOne := by ext x; simp [f,halfBranch]
  have ha (t : ℝ) (ht : t ∈ InnerValues bipyramid) :
      AnalyticAt ℝ (fun p : Param × ℝ => f p.1 p.2) (0,t) := by
    obtain ⟨i,j,hij,rfl⟩ := ht
    have hn := (inner_lt h6.2.1.1 hij.ne).ne'
    have a : AnalyticAt ℝ (fun p : Param × ℝ => 1-p.2) (0,⟪bipyramid i,bipyramid j⟫) :=
      analyticAt_const.sub analyticAt_snd
    simp only [f,halfBranch,invOne,one_div]
    exact (a.inv (sub_ne_zero.mpr hn)).add
      ((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_rexp.comp analyticAt_snd))
  obtain ⟨U,P,hu,_,hs⟩ := h12 f ha (by rw [h0]; exact h10.2.2.1)
  refine ⟨fun q => U (q,0),?_,?_⟩
  · have a : AnalyticAt ℝ (fun x : ℝ × Param => ((x.1,(0:ℝ)),x.2)) 0 :=
      (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
    exact hu.comp_of_eq a rfl
  · have ht : Tendsto (fun q : ℝ => (q,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hs] with q h
    exact ⟨_,h.1⟩

def SlicePoint (X : Points 7) (r : ℝ) (w : Points 7) : Prop :=
  inStableBlock w ∧ ∃ (F : Frame X) (Q : O), ∀ i,
    X (F.σ i) = Q (pentChart (0,r) w i)

def SliceCover : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Set (Points 7), IsOpen U ∧
    (∀ X, shape X = shape bipyramid → X ∈ U) ∧
    ∀ X ∈ U, Configuration X → HasType X C2 [1,2,2,2] →
      ∃ r w, 0 ≤ r ∧ r < ε ∧ ‖w‖ < ε ∧ SlicePoint X r w

def StableRecovery (W : Family) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ, 0 < q → q < ε → ∀ X, Configuration X →
    HasType X C2 [1,2,2,2] → ∀ r w, 0 ≤ r → r < ε → ‖w‖ < ε →
    SlicePoint X r w → Minimum (dot (halfBranch q)) (pentChart (0,r) w) →
    0 < r ∧ w = W q (0,r)

lemma slice_minimum {X : Points 7} {q r : ℝ} {w : Points 7}
    (hs : SlicePoint X r w) (hm : Minimum (dot (halfBranch q)) X) :
    Minimum (dot (halfBranch q)) (pentChart (0,r) w) := by
  obtain ⟨_,F,Q,h⟩ := hs
  have e : pentChart (0,r) w = diagonalAction Q.symm F.σ X := by
    funext i; simp [diagonalAction_apply,h]
  rw [e]
  exact ⟨⟨Q.symm.injective.comp (hm.1.1.comp F.σ.injective),
    fun i => by simp [diagonalAction_apply,hm.1.2]⟩,
    fun Y hy => by rw [diagonalAction_energy]; exact hm.2 Y hy⟩

theorem from_slice (hM615 : M615) (hM617 : M617) (hM503 : M503) (hM606 : M606)
    {W : Family} (hw : Reduced W) (cover : SliceCover) (recov : StableRecovery W) :
    M618 := by
  obtain ⟨d,hd,hmin⟩ := hM617
  obtain ⟨b,hb,hr⟩ := recov
  obtain ⟨s,hs,hsep⟩ := Metric.eventually_nhds_iff.mp (ray_injective hw hM615)
  obtain ⟨U,ho,hu,hc⟩ := cover (min b s) (lt_min hb hs)
  obtain ⟨t,ht,hnear⟩ := Metric.eventually_nhds_iff.mp (localization hM606 ho hu)
  refine ⟨min (min d t) (min b s), lt_min (lt_min hd ht) (lt_min hb hs),?_⟩
  intro q hq hl X hm
  obtain ⟨hdt,hbs⟩ := lt_min_iff.mp hl
  obtain ⟨Y,hy,_,hty⟩ := hmin q hq (lt_min_iff.mp hdt).1
  have htx := hasType_of_shape_eq Y X (hy.2 X hm).symm _ _ hty
  have hx := @hnear q (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hq]; exact (lt_min_iff.mp hdt).2) hq X hm
  obtain ⟨r,w,h0,h1,h2,hsl⟩ := hc X hx hm.1 htx
  obtain ⟨hrp,he⟩ := hr q hq (lt_min_iff.mp hbs).1 X hm.1 htx r w h0
    (lt_min_iff.mp h1).1 (lt_min_iff.mp h2).1 hsl (slice_minimum hsl hm)
  subst w
  obtain ⟨_,F,Q,e⟩ := hsl
  apply F.conclusion hm.1 htx _ hM503
  have ei : values X F.σ = fun k => entry W k (q,r) := by
    funext k
    unfold values
    rw [e,e,Q.inner_map_map]
    rfl
  rw [ei]
  apply @hsep (q,r) _ hrp
  rw [dist_zero_right,Prod.norm_def,max_lt_iff]
  simpa [Real.norm_eq_abs,abs_of_pos hq,abs_of_pos hrp] using
    And.intro (lt_min_iff.mp hbs).2 (lt_min_iff.mp h1).2

end Sphere.Proofs.M618Work
