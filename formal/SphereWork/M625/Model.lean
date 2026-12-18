import SphereWork.M625.Germs

/-!
# Fixing a single large exponent

All bounds involving the large exponent are imposed before choosing the
radius. The resulting parameters and germs stay fixed in the local argument.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


abbrev Profile := Plane → Plane → ℝ

structure Model (L c : ℝ) (W : Family) (P : Profile) : Prop where
  L_pos : 0 < L
  c_pos : 0 < c
  balance_pos : 0 < balancePent L c
  minimum : UniqueMin (potential L c 0) bipyramid
  stable_pos : ∀ w, inStableBlock w → w ≠ 0 →
    0 < secondVar (potential L c 0) bipyramid w
  kernel : ∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ
    (fun p : Plane × ℝ => potential L c p.1 p.2) (0,t)
  analyticW : AnalyticAt ℝ (fun x : Plane × Plane => W x.1 x.2) 0
  analyticP : AnalyticAt ℝ (fun x : Plane × Plane => P x.1 x.2) 0
  reduced : ∀ᶠ q in 𝓝 (0:Plane), reducedPent (potential L c q) (W q) (P q)
  radial : ∀ᶠ q in 𝓝 (0:Plane), radialDer (P q) 1 = 10 * (q.1 * criticalD (expPot 2))
  phase_zero : phaseDer (P 0) 1 = 0
  phase_rate : deriv (fun t => phaseDer (P (0,t)) 1) 0 < 0
  radial_pos : 0 < radialDer (P 0) 2
  determinant : mixedPent (P 0)^2 < radialDer (P 0) 2 * phaseDer (P 0) 2
  ring_sep : RingSeparation W

theorem Model.family {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P) : Reduced W :=
  ⟨h.analyticW,h.reduced.mono fun _ hw => ⟨_,_,hw⟩⟩

theorem Model.transverse {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P) :
    criticalD (expPot 2) ≠ 0 := by
  intro hz
  have hp := h.balance_pos
  simp [balancePent,hz] at hp

theorem Model.coefficients {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P) :
    ∀ᶠ q in 𝓝 (0:Plane), 0 < c+q.2 ∧ 0 < balancePent L (c+q.2)+q.1 := by
  have h₁ : Continuous (fun q : Plane => c+q.2) := by fun_prop
  have h₂ : Continuous (fun q : Plane => balancePent L (c+q.2)+q.1) := by
    unfold balancePent
    simp only [div_eq_mul_inv]
    fun_prop
  exact ((h₁.tendsto 0).eventually (lt_mem_nhds (by simpa using h.c_pos))).and
    ((h₂.tendsto 0).eventually (lt_mem_nhds (by simpa using h.balance_pos)))

theorem choose_model (hi : M611) (hs : M615) (ht : M621) (ha : M622) (hb : M623)
    (hc : M624) (hm : M610) (he : M612) : ∃ L c W P, Model L c W P := by
  obtain ⟨W₀,P₀,h₀⟩ := untuned_reduction hm he
  let c₀ := -phaseDer P₀ 1/pentKappa
  have hp : 0 < c₀ := (ha W₀ P₀ h₀).1
  have hl : 0 < c₀/2 := by positivity
  obtain ⟨ε,hε,hgap⟩ := gap_exists hs
  obtain ⟨A,hA⟩ := (ha W₀ P₀ h₀).2 ε hε
  obtain ⟨B,hB⟩ := hb W₀ P₀ h₀
  obtain ⟨C,hC⟩ := hc (c₀/2) (3*c₀/2) hl (by linarith)
  obtain ⟨D,hD⟩ := analytic_families hm he ht (b := 3*c₀/2) hl
  obtain ⟨T,_,hT,_,hT'⟩ := ht
  obtain ⟨L,hL⟩ := exists_gt (max T (max (max A B) (max C D)))
  simp only [max_lt_iff] at hL
  obtain ⟨c,hc',⟨W,P,hw,hp',hr,_,hz,hd,hrr,hdet⟩,_⟩ := hB L hL.2.1.2
  have ic : c ∈ Icc (c₀/2) (3*c₀/2) := Ioo_subset_Icc_self hc'
  have cp := hl.trans_le ic.1
  obtain ⟨hstable,hker,W₁,P₁,h₁⟩ := hD L hL.2.2.2 c ic
  have hbal := (hT' L hL.1).2 c cp
  refine ⟨L,c,W,P,hT.trans hL.1,cp,hbal.1,?_,hstable,hker,hw,hp',hr,?_,hz,hd,hrr,hdet,?_⟩
  · rw [potential_zero]
    exact hC L hL.2.2.1 c ic
  · have hq : ∀ᶠ q in 𝓝 (0:Plane), 0 < c+q.2 :=
      (show Continuous (fun q : Plane => c+q.2) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simpa using cp))
    filter_upwards [hr,h₁,hq] with q hq hq' hpos
    rw [same_radial hi hq hq'.1,hq'.2,potential,((hT' L hL.1).2 _ hpos).2.2]
  · obtain ⟨F,hF⟩ := hA L hL.2.1.1
    obtain ⟨W',P',h',_,hjet⟩ := (hF c ic).2.2.2
    have hbase : reducedPent (tunedPent L c 0) (W 0) (P 0) := by
      simpa using hr.self_of_nhds
    have near (p : Side) (i : Rim) : |ringSecondJet W p i - ringRate p i| < ε := by
      rw [ring_jet hbase h']
      exact hjet i (hop p) (hop_cases p)
    intro p i j hij
    by_contra hn
    have h₁ := abs_lt.mp (near p i)
    have h₂ := abs_lt.mp (near p j)
    apply (hgap p i j hn).not_ge
    rw [abs_le]
    constructor <;> linarith

end
end Sphere.Proofs.M625
