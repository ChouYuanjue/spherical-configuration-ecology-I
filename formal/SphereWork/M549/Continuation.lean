import SphereWork.M549.Kernel
import SphereWork.M549.Selection
import SphereWork.M549.LiftGeneric
import SphereWork.M549.Stable

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Family
open Contact
variable {ℓ : ℝ} {P : Family ℓ}

namespace Chart
variable (C : P.Chart)

def qualified (δ : ℝ) (z : Coord) := 0 < δ → C.Critical δ z →
  FullRank (C.view δ z) ∧ Lift.RowFull (C.view δ z) (cap δ) ∧
  positiveContact (C.view δ z) (cap δ) (P.g δ)

lemma qualified_near (h519 : M519) (h534 : M534) (h535 : M535) (h : P.strict) :
    ∀ᶠ p in 𝓝 ((0:ℝ),P.center), C.qualified p.1 p.2 := by
  obtain ⟨R⟩ := dual_exists h534
  filter_upwards [C.patch_near h,C.stable_weights R h519 h535,C.view_regular,
    C.view_tendsto.eventually (independence h534),
    (continuous_fst.tendsto ((0:ℝ),P.center)).eventually P.tunedJet]
    with p q w g rows k d c
  obtain ⟨r,beta,odd⟩ := w
  obtain ⟨cfg,rank,l⟩ := g
  have t := q d
  have b := t.profile.self_of_nhds
  have v := C.view_paired p.1 p.2
  have s := (b.adjacent d c).support v l beta
  have a := t.stationary d c k r
  have y : Symmetric (C.weights R p.1 p.2) := Dual.symmetry r v a
  exact ⟨rank,s.rank (rows cfg.2),s.positive a
    (fun _ => full_positive v l y (t.positive_even d c k a) odd a cfg rank)⟩

end Chart

private lemma continue_type (h507 : M507) (h509 : M509) (h512 : M512)
    {c δ : ℝ} (hc : 0 < c) (r : cap δ < 1) {X : Points 8}
    (m : capMin (P.g δ) (cap δ) X) (f : FullRank X)
    (a : positiveContact X (cap δ) (P.g δ)) (b : Lift.RowFull X (cap δ))
    (u : ∀ Y, capMin (P.g δ) (cap δ) Y → shape Y = shape X)
    {z : ℝ × ℝ} (t : phaseType X z) :
    ∀ᶠ H in atTop, ∃ Y : Points 8, regularMin (cappedPot (P.g δ) (cap δ) c H) Y ∧
      phaseType Y z := by
  have lift {G L} (e : HasType X G L) :
      ∀ᶠ H in atTop, ∃ Y : Points 8, regularMin (cappedPot (P.g δ) (cap δ) c H) Y ∧
        HasType Y G L :=
    Lift.finite_penalty h507 h509 h512 ((P.whole δ).of_le (by simp))
      (fun t => ((P.whole δ).differentiable (by simp) t).hasDerivAt)
      (fun t => (P.g_diff2 δ t).hasDerivAt) r hc m f (fun Y _ => u Y) a (.inl b) e
      (Stability.fixed_type m.1 f)
  unfold phaseType at t ⊢
  split_ifs at t ⊢ <;> exact lift t

theorem continue_phase (h507 : M507) (h509 : M509) (h512 : M512)
    (h519 : M519) (h534 : M534) (h535 : M535) (h548 : M548) (h : P.strict)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ H in atTop, ∃ X : Points 8,
      regularMin (cappedPot (P.g δ) (cap δ) c H) X ∧ phaseType X (phasePoint ℓ P.a P.b) := by
  obtain ⟨C⟩ := P.chart_exists
  have e := C.select h519 h534 h535 h548 h (A := C.qualified) (C.qualified_near h519 h534 h535 h)
  filter_upwards [e,cap_near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ u r d
  obtain ⟨y,q,m,k,v,t⟩ := u
  obtain ⟨f,b,a⟩ := q d k
  exact continue_type (P := P) h507 h509 h512 hc r.2 m f a b v t

end Family

end Sphere.Proofs.M549Work
