import SphereWork.M506.Branch
import SphereWork.M506.Compact
import SphereWork.M506.Choose

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n k m r : ℕ} {f : ℝ → ℝ} {ε : ℝ}

/-- First take a common neighbourhood for *all* branches. Only after
capturing every global minimum do we compare the finitely many values. -/
theorem winner {ι : Type} [Finite ι] [Nonempty ι]
    (h203 : M203) (h204 : M204) (hn : n = 7 ∨ n = 8) (hf : Model k f)
    (X : ι → Points n) (hx : ∀ i, Minimum (dot f) (X i))
    (covering : ∀ Y, Minimum (dot f) Y → ∃ i, shape (X i) = shape Y)
    (b : ∀ i, Branch (X i) m r)
    (hb : ∀ i, ∀ᶠ w in 𝓝 0, (b i).Ready f ε w) :
    ∃ i w, ∀ᶠ z in 𝓝 w, (b i).Ready f ε z ∧ (∀ j, 0 < z j) ∧
      Minimum (dot (withNodes f z)) ((b i).point z) := by
  let A := {Y : Points n | ∃ i, dist (shape (X i)) (shape Y) < (b i).δ}
  have ha (Y : Points n) (h : Minimum (dot f) Y) : A ∈ 𝓝 Y := by
    obtain ⟨i,e⟩ := covering Y h
    have a := (shape_lipschitz.continuous.tendsto Y).eventually
      (ball_mem_nhds _ (b i).pos)
    filter_upwards [a] with Z hZ
    refine ⟨i,?_⟩
    rw [e,dist_comm]
    exact hZ
  let F (i : ι) (w : Vec m) := Energy (dot (withNodes f w)) ((b i).point w)
  let P (w : Vec m) := (∀ i, (b i).Ready f ε w) ∧
    ∃ j, Minimum (dot (withNodes f w)) ((b j).point w)
  have h : ∀ᶠ w in 𝓝 0, P w ∧ ∀ i, ContinuousAt (F i) w := by
    filter_upwards [localize m h203 h204 hn hf ha, eventually_all.mpr hb] with w hw hw'
    obtain ⟨Y,⟨j,hj⟩,hy⟩ := hw
    refine ⟨⟨hw',j,(hw' j).captures Y hy hj⟩,?_⟩
    intro i
    have cp : ContinuousAt (b i).point w :=
      (slice_smooth (hx i).1).continuous.continuousAt.comp (hw' i).smooth.continuousAt
    have cz : ContinuousAt (fun z => (z,(b i).point z)) w := continuousAt_id.prodMk cp
    have e := (energy_smooth (m := m) (n := n) hf.smooth).continuous.continuousAt.comp cz
    simp only [Function.comp_def] at e
    exact e
  obtain ⟨i,w,hw⟩ := select F h
  refine ⟨i,w,?_⟩
  filter_upwards [hw] with z hz
  obtain ⟨⟨hr,j,hj⟩,hp,hmin⟩ := hz
  exact ⟨hr i,hp,(hr i).config,fun Y hY => (hmin j).trans (hj.2 Y hY)⟩

end Sphere.Proofs.M506Work
