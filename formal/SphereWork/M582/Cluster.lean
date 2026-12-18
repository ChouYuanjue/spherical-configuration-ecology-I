import SphereWork.M582.Calculus

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ} {K : Set V} {g : V → ℝ} {a : Fin k → V → ℝ}

/-- M507 in an arbitrary finite-dimensional ambient space. -/
lemma cluster (h507 : M507) (hk : IsCompact K) (cg : Continuous g)
    (ca : ∀ i, Continuous (a i)) (feas : ∃ z ∈ K, ∀ i, a i z ≤ 0)
    {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) {p : ℕ → V} {x : V}
    (hp : ∀ j, p j ∈ K ∧ ∀ z ∈ K,
      highPenalty g a 1 (H j) (p j) ≤ highPenalty g a 1 (H j) z)
    (hx : Tendsto p atTop (𝓝 x)) :
    x ∈ K ∧ (∀ i, a i x ≤ 0) ∧ ∀ z ∈ K, (∀ i, a i z ≤ 0) → g x ≤ g z := by
  let e := coord V
  let A := e.symm '' K
  have hA := hk.image e.symm.continuous
  have mem (v : V) (h : v ∈ K) : e.symm v ∈ A := ⟨v,h,rfl⟩
  have back (v) (h : v ∈ A) : e v ∈ K := by
    obtain ⟨w,hw,rfl⟩ := h
    rwa [e.apply_symm_apply]
  let f := fun v => g (e v)
  let b := fun i v => a i (e v)
  have heq (s : ℝ) (v) : highPenalty f b 1 s v = highPenalty g a 1 s (e v) := rfl
  have af : ∃ z ∈ A, ∀ i, b i z ≤ 0 := by
    obtain ⟨z,hz,cz⟩ := feas
    exact ⟨e.symm z,mem z hz,by simpa only [b,e.apply_symm_apply] using cz⟩
  have m (j) : e.symm (p j) ∈ A ∧ ∀ z ∈ A,
      highPenalty f b 1 (H j) (e.symm (p j)) ≤ highPenalty f b 1 (H j) z := by
    refine ⟨mem _ (hp j).1, fun z hz => ?_⟩
    rw [heq,heq,e.apply_symm_apply]
    exact (hp j).2 _ (back z hz)
  have cf : Continuous f := cg.comp e.continuous
  have cb (i) : Continuous (b i) := (ca i).comp e.continuous
  obtain ⟨h₁,h₂,h₃⟩ := h507 _ k A f b 1 H (fun j => e.symm (p j)) (e.symm x)
    hA cf.continuousOn.lowerSemicontinuousOn (fun i => (cb i).continuousOn)
    af zero_lt_one hH m ((e.symm.continuous.tendsto x).comp hx)
  have h := back _ h₁
  simp only [f,b,e.apply_symm_apply] at h h₂ h₃
  refine ⟨h,h₂,fun z hz zf => ?_⟩
  simpa only [e.apply_symm_apply] using h₃ _ (mem z hz) (by simpa only [e.apply_symm_apply] using zf)

theorem global_near (h507 : M507) (hk : IsCompact K) (cg : Continuous g)
    (ca : ∀ i, Continuous (a i)) (feas : ∃ z ∈ K, ∀ i, a i z ≤ 0)
    {R : V → Prop}
    (good : ∀ x ∈ K, (∀ i, a i x ≤ 0) →
      (∀ z ∈ K, (∀ i, a i z ≤ 0) → g x ≤ g z) → ∀ᶠ v in 𝓝 x, R v) :
    ∀ᶠ H in atTop, ∀ p ∈ K, (∀ z ∈ K, highPenalty g a 1 H p ≤ highPenalty g a 1 H z) →
      R p := by
  by_contra h
  obtain ⟨H,hH,bad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  push Not at bad
  choose p hp hmin hn using bad
  obtain ⟨x,_,φ,hφ,hx⟩ := hk.tendsto_subseq hp
  obtain ⟨mx,fx,m⟩ := cluster h507 hk cg ca feas (hH.comp hφ.tendsto_atTop)
    (p := p ∘ φ) (fun j => ⟨hp _,hmin _⟩) hx
  obtain ⟨i,h⟩ := (hx.eventually (good x mx fx m)).exists
  exact hn (φ i) h

end Sphere.Proofs.M582Work
