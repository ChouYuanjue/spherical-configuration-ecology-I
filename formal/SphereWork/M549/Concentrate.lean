import SphereWork.M549.Localization
import SphereWork.M549.Center
import SphereWork.M549.Wide

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! The O(δ) result for the half-turn parameters, followed by the
inverse-angle estimate, puts scaled representatives in a fixed compact
box. We can therefore localize them by testing a single inward
competitor at each non-minimizing limit point. -/

def unstretch (δ : ℝ) (v : Coord) : Coord :=
  ((v.1+v.2.1)/radius δ,(v.1-v.2.1)/radius δ,v.2.2/(radius δ)^2)

lemma stretch_inv {δ : ℝ} (hd : 0 < δ) (v : Coord) :
    stretch δ (unstretch δ v) = v := by
  have hr := rad_pos hd
  ext <;> simp only [stretch,unstretch,uh,vh] <;> field_simp <;> ring

lemma inv_stretch {δ : ℝ} (hd : 0 < δ) (z : Coord) :
    unstretch δ (stretch δ z) = z := by
  have hr := rad_pos hd
  ext <;> simp only [stretch,unstretch,uh,vh] <;> field_simp <;> ring

lemma heights {δ C : ℝ} (hd : 0 < δ) {u v ψ : ℝ} (hv : 0 ≤ v) (hu : v ≤ u)
    (hb : |u| + |v| + |ψ| ≤ C * δ) :
    let z := unstretch δ (u,v,ψ)
    oriented z ∧ z.1 ≤ C / eightL ∧ ‖((u,v,ψ):Coord)‖ ≤ C*δ := by
  have hr := rad_pos hd
  have hp := hv.trans hu
  have h := hb
  rw [abs_of_nonneg hp,abs_of_nonneg hv] at h
  simp only [unstretch,oriented,Prod.norm_def,Real.norm_eq_abs]
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hu) hr.le,div_le_div_of_nonneg_right
    (by linarith) hr.le⟩,?_,?_⟩
  · rw [div_le_div_iff₀ hr L_pos,radius]
    have e : u+v ≤ C*δ := by linarith [abs_nonneg ψ]
    nlinarith [mul_le_mul_of_nonneg_right e L_pos.le]
  · rw [max_le_iff,max_le_iff]
    exact ⟨by linarith [abs_nonneg v,abs_nonneg ψ],
      by linarith [abs_nonneg u,abs_nonneg ψ],by linarith [abs_nonneg u,abs_nonneg v]⟩

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

lemma bounded_repr (h519 : M519) (h534 : M534) (h535 : M535) :
    ∃ R : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ X, capMin (P.g δ) (cap δ) X →
      ∃ z : Coord, shape X = shape (shapeAt δ z) ∧ oriented z ∧ ‖z‖ ≤ R := by
  obtain ⟨C,hC,h⟩ := P.localize_half h519 h534 h535
  let B := C / eightL
  obtain ⟨r,hr,a⟩ := P.angle_bound B
  refine ⟨max B r⁻¹,?_⟩
  filter_upwards [h,P.bound_and_existence,self_mem_nhdsWithin,ev_mul_lt C hr,ev_mul_lt 1 hr]
    with δ hn he hd hb hδ X hX
  have d : 0 < δ := hd
  obtain ⟨u,v,ψ,hv,hu,hy,hs⟩ := hn X hX
  let z := unstretch δ (u,v,ψ)
  have t : stretch δ z = (u,v,ψ) := stretch_inv d _
  have e : shapeAt δ z = inHalf (cap δ) u v ψ := by
    change inHalf (cap δ) (stretch δ z).1 (stretch δ z).2.1 (stretch δ z).2.2 = _
    rw [t]
  have sh : shape X = shape (shapeAt δ z) := by rw [e]; exact hs
  obtain ⟨o,x,y⟩ := heights d hv hu hy
  change oriented z at o
  change z.1 ≤ B at x
  refine ⟨z,sh,o,?_⟩
  have w : |z.2.2| ≤ r⁻¹ := a δ z (by rw [abs_of_pos d]; linarith) (by rw [t]; exact y.trans_lt hb)
    (by unfold uh; apply abs_le.mpr; constructor <;> linarith [o.1,o.2])
    (by unfold vh; apply abs_le.mpr; constructor <;> linarith [o.1,o.2])
    (he.2 z (capMin_shape hX sh))
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (o.1.trans o.2),abs_of_nonneg o.1]
  exact max_le (x.trans (le_max_left _ _))
    (max_le ((o.2.trans x).trans (le_max_left _ _)) (w.trans (le_max_right _ _)))

private lemma compare_near {g : ℝ → Coord → ℝ} {y z : Coord}
    (cy : ContinuousAt (Function.uncurry g) (0,y))
    (cz : ContinuousAt (Function.uncurry g) (0,z)) (c : g 0 y < g 0 z) :
    ∀ᶠ p in 𝓝 ((0:ℝ),z), g p.1 y < g p.1 p.2 := by
  have b : ContinuousAt (fun p : ℝ × Coord => g p.1 y) (0,z) :=
    cy.comp (f := fun p : ℝ × Coord => (p.1,y)) (x := (0,z))
      (continuousAt_fst.prodMk continuousAt_const)
  exact b.eventually_lt cz c

private lemma exclude (h548 : M548) (h : P.strict) {E : ℝ → Coord → Prop}
    (e : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), E p.1 p.2) (z : Coord) :
    ∀ᶠ p in 𝓝 ((0:ℝ),z), 0 < p.1 → oriented p.2 → P.wins p.1 p.2 → E p.1 p.2 := by
  by_cases hz : z = P.center
  · subst z
    exact e.mono fun _ hp _ _ _ => hp
  by_cases o : oriented z
  · by_cases m : admissible 0 z
    · have better : P.limitCost P.center < P.limitCost z :=
        lt_of_not_ge fun v => hz (P.cost_unique h548 h o m v)
      obtain ⟨y,hx,hy,c⟩ := P.inward h better
      have low := compare_near (g := P.cost) (P.cost_smooth y).continuousAt
        (P.cost_smooth z).continuousAt (by rw [P.cost_zero,P.cost_zero]; exact c)
      have fst := continuous_fst.tendsto ((0:ℝ),z)
      filter_upwards [low,fst.eventually (interior_feasible hx hy),fst.eventually P.tunedJet]
        with p hlow hp ht hd _ hw
      exact (not_le_of_gt hlow (P.compare hd ht hw hp.1 hp.2)).elim
    · unfold admissible at m
      push Not at m
      obtain ⟨i,hi⟩ := m
      have ev : ∀ᶠ p in 𝓝 ((0:ℝ),z), 0 < scaledFace i p.1 p.2 :=
        continuousAt_const.eventually_lt (face_smooth i z).continuousAt hi
      filter_upwards [params_good z,ev] with p hp hpos hd _ hw
      exact (not_le_of_gt hpos ((admissible_iff hd hp).mpr hw.2.1 i)).elim
  · have u : {z | oriented z}ᶜ ∈ 𝓝 z := oriented_closed.isOpen_compl.mem_nhds o
    filter_upwards [(continuous_snd.tendsto ((0:ℝ),z)) u] with p hp _ ho
    exact (hp ho).elim

theorem repr_near (h519 : M519) (h534 : M534) (h535 : M535) (h548 : M548) (h : P.strict)
    {E : ℝ → Coord → Prop} (e : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), E p.1 p.2) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ X, capMin (P.g δ) (cap δ) X →
      ∃ z, shape X = shape (shapeAt δ z) ∧ oriented z ∧ E δ z := by
  obtain ⟨R,r⟩ := P.bounded_repr h519 h534 h535
  have ev : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ z ∈ Metric.closedBall (0:Coord) R,
      0 < δ → oriented z → P.wins δ z → E δ z :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z _ =>
      P.exclude h548 h e z
  filter_upwards [r,ev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ hr he hd X hX
  obtain ⟨z,sh,o,hz⟩ := hr X hX
  exact ⟨z,sh,o,he z (by simpa [Metric.mem_closedBall]) hd o (capMin_shape hX sh)⟩

end Family

end Sphere.Proofs.M549Work
