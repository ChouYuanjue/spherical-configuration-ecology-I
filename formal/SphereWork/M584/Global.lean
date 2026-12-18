import SphereWork.M584.Choose
import SphereWork.M584.Locate

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {X : Points 8} {f g : ℝ → ℝ} {B D r : ℝ} {x : sectionSpace X}

private lemma compare_on_ball (h122 : M122)
    (eg : ∀ t : ℝ, Real.exp t - (1+t) = t^2 * g t) (b : 0 < B) (bd : D ≤ B)
    (best : BestOn (adjusted f g D B⁻¹) X r x)
    (hx : Eligible (adjusted f g D B⁻¹) (sliceMap X x))
    (y : sectionSpace X) (my : y ∈ closedBall (0 : sectionSpace X) r)
    (cy : UnitPoints (sliceMap X y)) :
    Energy (dot (third f B)) (sliceMap X x) ≤ Energy (dot (third f B)) (sliceMap X y) ∧
    (Energy (dot (third f B)) (sliceMap X y) ≤ Energy (dot (third f B)) (sliceMap X x) →
      y = x) := by
  have e := energy_gap (f := f) h122 eg b D hx.1.2 cy hx.2.1
  have hn : 0 ≤ (B-D)*‖∑ i, sliceMap X y i‖^2 / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr bd) (sq_nonneg _)) (by norm_num)
  obtain ⟨lo,eq⟩ := best.2 y my
  constructor
  · linarith only [lo,e,hn]
  · intro le
    exact eq (by linarith only [lo,e,hn,le])

private lemma global_best (h122 : M122)
    (eg : ∀ t : ℝ, Real.exp t - (1+t) = t^2 * g t) (b : 0 < B) (bd : D ≤ B)
    (cx : Configuration X) (hr : 0 < r)
    (best : BestOn (adjusted f g D B⁻¹) X r x)
    (hx : Eligible (adjusted f g D B⁻¹) (sliceMap X x))
    (close : ∀ Y : Points 8, Configuration Y →
      Energy (dot (third f B)) Y ≤ Energy (dot (third f B)) X →
        ∃ v : sectionSpace X, ‖v‖ < r ∧ shape Y = shape (sliceMap X v)) :
    UniqueMin (third f B) (sliceMap X x) := by
  have cmp := compare_on_ball h122 eg b bd best hx
  have ref : Energy (dot (third f B)) (sliceMap X x) ≤ Energy (dot (third f B)) X := by
    have h := (cmp 0 (mem_closedBall_self hr.le) (by rw [slice_zero]; exact cx.2)).1
    rwa [slice_zero] at h
  have uniq (Y : Points 8) (cy : Configuration Y)
      (le : Energy (dot (third f B)) Y ≤ Energy (dot (third f B)) (sliceMap X x)) :
      shape Y = shape (sliceMap X x) := by
    obtain ⟨v,hv,e⟩ := close Y cy (le.trans ref)
    rw [energy_shape _ e] at le
    have nv : normalSlice X v.val := v.property
    have eq := (cmp v (mem_closedBall_zero_iff.mpr hv.le) (unit_slice cx nv.1)).2 le
    rwa [eq] at e
  refine ⟨⟨hx.1,fun Y cy => ?_⟩,fun Y m => uniq Y m.1 (m.2 _ hx.1)⟩
  by_contra! h
  exact h.ne (energy_shape _ (uniq Y cy h.le))

/-- Centered regularity plus a strict collision gap suffice. Work with
a fixed positive penalty and then add the excess square, which is zero
at the symmetric minimizer and nonnegative at every competitor. -/
theorem release (h122 : M122) (h501 : M501) (hf : ContDiff ℝ 3 f)
    (cx : centeredRegular f X) (col : NoCollision f X)
    (rk : FullRank X) (tx : HasType X D2d [4,4])
    (rank : ∀ᶠ Y in 𝓝 X, Configuration Y → HasType Y D2d [4,4] → EdgeRank Y 2) :
    ∀ᶠ B in atTop, attainedRank 8 (third f B) D2d [4,4] 2 := by
  obtain ⟨D,_,hp⟩ := fixed_penalty hf cx.1.2 cx.2.1 cx.2.2.2
  obtain ⟨g,hg,eg⟩ := tail_two
  obtain ⟨r,hr,hbest⟩ := choose_best h501 cx.1 rk tx rank hf hg hp
  obtain ⟨d,hd,ha⟩ := align cx.1 hr
  filter_upwards [localize h122 hf hg eg cx col hd,
    tendsto_inv_atTop_zero.eventually hbest,eventually_ge_atTop D,eventually_gt_atTop (0:ℝ)]
    with B hloc hb bd b
  obtain ⟨x,best,hx⟩ := hb
  have m := global_best h122 eg b bd cx.1 hr best hx
    (fun Y cy le => ha Y cy (hloc Y cy.2 le).2)
  obtain ⟨_,sx,ty,ry,py⟩ := hx
  exact ⟨_,⟨m,transfer_positive hf hg eg b bd m.1 sx py⟩,ty,ry⟩

end Sphere.Proofs.M584Work
