import SphereWork.M549.Persist

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Family
variable {ℓ : ℝ} {P : Family ℓ}

def xweight (P : Family ℓ) (D : Coord →L[ℝ] ℝ) := if P.p = 1 then -D eX else 0
def yweight (P : Family ℓ) (D : Coord →L[ℝ] ℝ) := if P.q = 1 then -D eY else 0

lemma dual_eq {D : Coord →L[ℝ] ℝ} (h : ∀ w, P.free w → D w = 0) (w : Coord) :
    D w + P.xweight D * w.1 + P.yweight D * w.2.1 = 0 := by
  let x := if P.p = 1 then w.1 else 0
  let y := if P.q = 1 then w.2.1 else 0
  have e : P.free (w - x • eX - y • eY) := by
    exact ⟨fun k => by simp [x,k,eX,eY],fun k => by simp [y,k,eX,eY]⟩
  have v := h _ e
  simp only [map_sub,map_smul,smul_eq_mul] at v
  by_cases i : P.p = 1 <;> by_cases j : P.q = 1 <;>
    simp [x,y,xweight,yweight,i,j] at v ⊢ <;> linarith

private lemma min_line {E : Coord → ℝ} {y : Coord} (c : ContDiffAt ℝ 2 E y)
    (m : ∀ᶠ z in 𝓝 y, P.safe z → E y ≤ E z) (w : Coord)
    (s : ∀ᶠ t in 𝓝 (0:ℝ), P.safe (y+t•w)) : fderiv ℝ E y w = 0 := by
  have t : Tendsto (fun t : ℝ => y+t•w) (𝓝 0) (𝓝 y) := by
    simpa using (line_deriv y w 0).continuousAt.tendsto
  have h : IsLocalMin (fun t : ℝ => E (y+t•w)) 0 := by
    filter_upwards [s,t.eventually m] with a ha hb
    simpa using hb ha
  refine h.hasDerivAt_eq_zero ?_
  simpa using (Lift.line_eventually (w := w) c).self_of_nhds

private lemma saturation {E : Coord → ℝ} {y : Coord} (c : ContDiffAt ℝ 2 E y)
    (s : P.safe y) (m : ∀ᶠ z in 𝓝 y, P.safe z → E y ≤ E z)
    (a : P.p = 1 → fderiv ℝ E y eX < 0) (b : P.q = 1 → fderiv ℝ E y eY < 0) :
    P.tight y ∧ ∀ w, P.free w → fderiv ℝ E y w = 0 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    by_contra bad
    have lt := lt_of_le_of_ne (s.1 x) bad
    apply (a x).ne
    apply min_line c m
    filter_upwards [Iio_mem_nhds (sub_pos.mpr lt)] with t ht
    have r : t < 1-y.1 := ht
    exact ⟨fun _ => by simp [eX]; linarith,fun h => by simpa [eX] using s.2 h⟩
  · intro x
    by_contra bad
    have lt := lt_of_le_of_ne (s.2 x) bad
    apply (b x).ne
    apply min_line c m
    filter_upwards [Iio_mem_nhds (sub_pos.mpr lt)] with t ht
    have r : t < 1-y.2.1 := ht
    exact ⟨fun h => by simpa [eY] using s.1 h,fun _ => by simp [eY]; linarith⟩
  · intro w hw
    apply min_line c m
    exact Eventually.of_forall fun _ => ⟨fun k => by simpa [hw.1 k] using s.1 k,
      fun k => by simpa [hw.2 k] using s.2 k⟩

namespace Chart
variable (C : P.Chart)
def minAt (δ : ℝ) (y : Coord) := P.wins δ (C.inv δ y)
def lambdaX (δ : ℝ) (y : Coord) := P.xweight (fderiv ℝ (C.cost δ) y)
def lambdaY (δ : ℝ) (y : Coord) := P.yweight (fderiv ℝ (C.cost δ) y)

structure Critical (δ : ℝ) (y : Coord) : Prop where
  tight : P.tight y
  smooth : ContDiffAt ℝ 2 (C.cost δ) y
  downX : P.p = 1 → fderiv ℝ (C.cost δ) y eX < 0
  downY : P.q = 1 → fderiv ℝ (C.cost δ) y eY < 0
  flat : ∀ w, P.free w → fderiv ℝ (C.cost δ) y w = 0
  curved : ∀ w, w ≠ 0 → P.free w → 0 < hessAt (C.cost δ) y w

lemma safety (h : P.strict) :
    ∀ᶠ p in 𝓝 ((0:ℝ),P.center), nearBase (params p.1 (C.inv p.1 p.2)) ∧
      (P.safe p.2 ↔ admissible p.1 (C.inv p.1 p.2)) := by
  filter_upwards [C.right,C.tendsto.eventually (params_good _),
    C.tendsto.eventually (P.inactive_near h)] with p v hp hi
  refine ⟨hp,?_⟩
  have e := P.safe_iff hi
  rw [v] at e
  exact e

lemma critical_near (h : P.strict) :
    ∀ᶠ p in 𝓝 ((0:ℝ),P.center), 0 < p.1 → C.minAt p.1 p.2 → C.Critical p.1 p.2 := by
  have fst := continuous_fst.tendsto ((0:ℝ),P.center)
  filter_upwards [(C.safety h).eventually_nhds,fst.eventually P.tunedJet,C.near_descent h,
    C.near_positive h,C.cost_C2.eventually (by norm_num)] with p ep ht d u c hd hw
  have ev := open_test (x := p.1) (y := p.2)
    (f := fun δ y => nearBase (params δ (C.inv δ y)) ∧ (P.safe y ↔ admissible δ (C.inv δ y))) ep
  obtain ⟨a,b⟩ := ev.self_of_nhds
  have s : P.safe p.2 := b.mpr ((admissible_iff hd a).mpr hw.2.1)
  have m : ∀ᶠ z in 𝓝 p.2, P.safe z → C.cost p.1 p.2 ≤ C.cost p.1 z := by
    filter_upwards [ev] with z hz safe
    exact P.compare hd ht hw hz.1 (hz.2.mp safe)
  have f := fixed_smooth c
  obtain ⟨tight,v⟩ := saturation f s m d.1 d.2
  exact ⟨tight,f,d.1,d.2,v,u⟩

end Chart
end Family

end Sphere.Proofs.M549Work
