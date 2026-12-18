import SphereWork.M613.Variation
import SphereWork.M613.AdmissibleRay
import SphereWork.M613.Extract
import SphereWork.M613.RayInput

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Filter
open scoped BigOperators Topology RealInnerProductSpace

def branchInput (W : ℝ × ℝ → Points 7) (r : ℝ) : Points 7 :=
  criticalMode (r,0)+W (r,0)

def trialInput (p A r : ℝ) : Points 7 :=
  criticalMode (r,0)+quarticResponse p A r

private theorem modeInput_eq : (fun r : ℝ => criticalMode (r,0)) =
    fun r => r^1 • criticalMode (1,0) := by
  funext r i
  have Hr := rayMode r i
  simpa using Hr

private theorem trialResponse_eq (p A : ℝ) : quarticResponse p A =
    fun r => r^2 • quarticResponse p A 1 := by
  funext r i
  exact rayResponse p A r i

private theorem monomialSmooth (m : ℕ) (X : Points 7) :
    pointSmooth (fun r : ℝ => r^m • X) := by
  intro i j
  change ContDiffAt ℝ 4 (fun r : ℝ => r^m*X i j) 0
  fun_prop

private theorem monomialJet (m n : ℕ) (hn : n ≤ 4) (X : Points 7) :
    jetPoint (fun r : ℝ => r^m • X) n = if n=m then X else 0 := by
  funext i
  apply PiLp.ext
  intro j
  rw [jetPoint_apply]
  change coeff (fun r : ℝ => r^m * X i j) n = _
  simp_rw [mul_comm _ (X i j)]
  rw [coeff_const_mul _ (by fun_prop) n hn,coeff_pow]
  by_cases h : n=m <;> simp [h]

private theorem jetPoint_add {U V : ℝ → Points 7}
    (hU : pointSmooth U) (hV : pointSmooth V) (n : ℕ) (hn : n≤4) :
    jetPoint (fun r => U r+V r) n = jetPoint U n+jetPoint V n := by
  funext i
  apply PiLp.ext
  intro j
  simp only [Pi.add_apply,PiLp.add_apply,jetPoint_apply]
  exact coeff_add (hU i j) (hV i j) n hn

private theorem paramAnalytic : AnalyticAt ℝ (fun r : ℝ => (r,(0:ℝ))) 0 :=
  analyticAt_id.prod analyticAt_const

private theorem WcoordAnalytic {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (i : Fin 7) (j : Fin 3) :
    AnalyticAt ℝ (fun r : ℝ => W (r,0) i j) 0 := by
  let lin : ℝ → ℝ × ℝ := fun r => (r,0)
  let g : Points 7 → ℝ := componentCLM i j
  have hg : AnalyticAt ℝ g (W 0) := (componentCLM i j).analyticAt (W 0)
  have hgw : AnalyticAt ℝ (g ∘ W) (0 : ℝ × ℝ) :=
    AnalyticAt.comp (g := g) (f := W) hg h.2.1
  change AnalyticAt ℝ ((g ∘ W) ∘ lin) 0
  exact AnalyticAt.comp_of_eq (g := g ∘ W) (f := lin) hgw paramAnalytic rfl

private theorem WrayJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (n : ℕ) :
    jetPoint (fun r => W (r,0)) n = (1/(n.factorial : ℝ)) • jet W n (1,0) := by
  funext i
  apply PiLp.ext
  intro j
  rw [jetPoint_apply]
  have he := WCoordLine h n (1,0) i j
  have E : (fun r : ℝ => W (r • ((1,0) : ℝ × ℝ)) i j) =
      fun r => W (r,0) i j := by funext r; simp
  rw [E] at he
  simp only [Pi.smul_apply, PiLp.smul_apply,smul_eq_mul,coeff,he,div_eq_mul_inv,mul_comm,mul_one,one_mul]

theorem branchInputSmooth {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) : pointSmooth (branchInput W) := by
  intro i j
  have e := congrArg (fun g : ℝ → Points 7 => fun r => g r i j) modeInput_eq
  change ContDiffAt ℝ 4 (fun r => criticalMode (r,0) i j + W (r,0) i j) 0
  rw [show (fun r => criticalMode (r,0) i j+W (r,0) i j) =
      (fun r => (r^1 • criticalMode (1,0)) i j+W (r,0) i j) by
        funext r; rw [congrFun e r]]
  exact (monomialSmooth 1 (criticalMode (1,0)) i j).add (WcoordAnalytic h i j).contDiffAt

theorem trialInputSmooth (p A : ℝ) : pointSmooth (trialInput p A) := by
  intro i j
  change ContDiffAt ℝ 4 (fun r => criticalMode (r,0) i j+quarticResponse p A r i j) 0
  have e : (fun r : ℝ => criticalMode (r,0) i j + quarticResponse p A r i j) =
      (fun r : ℝ => ((r^1) • criticalMode (1,0)) i j +
        ((r^2) • quarticResponse p A 1) i j) := by
    funext r
    rw [rayMode r i,rayResponse p A r i]
    simp
  rw [e]
  exact (monomialSmooth 1 (criticalMode (1,0)) i j).add
    (monomialSmooth 2 (quarticResponse p A 1) i j)

private theorem stableSmul (a : ℝ) (X : Points 7) (h : inStableBlock X) :
    inStableBlock (a • X) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    simp [Pi.smul_apply,real_inner_smul_right,h.1.1 i]
  · intro v hv
    simp [Pi.smul_apply,real_inner_smul_left,← Finset.mul_sum,h.1.2 v hv]
  · intro z
    simp [Pi.smul_apply,real_inner_smul_left,← Finset.mul_sum,h.2 z]

private theorem trialJet (p A : ℝ) (n : ℕ) (hn : n≤4) :
    jetPoint (trialInput p A) n =
      (if n=1 then criticalMode (1,0) else 0) +
      (if n=2 then quarticResponse p A 1 else 0) := by
  have e : trialInput p A = fun r => r^1 • criticalMode (1,0) + r^2 • quarticResponse p A 1 := by
    funext r
    change criticalMode (r,0)+quarticResponse p A r = _
    rw [congrFun modeInput_eq r,congrFun (trialResponse_eq p A) r]
  rw [e]
  rw [jetPoint_add (monomialSmooth _ _) (monomialSmooth _ _) n hn,
    monomialJet _ _ hn,monomialJet _ _ hn]

private theorem branchJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (n : ℕ) (hn : n≤4) :
    jetPoint (branchInput W) n =
      (if n=1 then criticalMode (1,0) else 0) +
      (1/(n.factorial:ℝ)) • jet W n (1,0) := by
  have e : branchInput W = fun r => r^1 • criticalMode (1,0)+W (r,0) := by
    funext r
    change criticalMode (r,0)+W (r,0) = _
    rw [congrFun modeInput_eq r]
  rw [e]
  rw [jetPoint_add (monomialSmooth _ _) (fun i j => (WcoordAnalytic h i j).contDiffAt) n hn,
    monomialJet _ _ hn,WrayJet h]

theorem branchNear {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) :
    alongEnergy (rawChart (branchInput W)) =ᶠ[𝓝 (0 : ℝ)] fun r => P (r^2,r^10) := by
  obtain ⟨_,_,_,δ,hδ,hx⟩ := h
  have hn : Continuous (fun r : ℝ => (r,(0:ℝ))) := by fun_prop
  have hn' : ∀ᶠ r : ℝ in 𝓝 0, ‖(r,(0:ℝ))‖ < δ :=
    (continuous_norm.comp hn).continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hn'] with r hr
  have e := (hx (r,0) hr).2.2.1
  rw [show pentInvariant (r,0) = (r^2,r^10) by simp [pentInvariant,tenthHarmonic]] at e
  exact e.symm

theorem localCompare {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (p A : ℝ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), alongEnergy (rawChart (branchInput W)) r ≤ rayEnergy p A r := by
  obtain ⟨_,_,_,δ,hδ,hx⟩ := h
  have hn : Continuous (fun r : ℝ => (r,(0:ℝ))) := by fun_prop
  have hn' : ∀ᶠ r : ℝ in 𝓝 0, ‖(r,(0:ℝ))‖ < δ :=
    (continuous_norm.comp hn).continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  have hw : ContinuousAt (quarticResponse p A) 0 := by
    rw [trialResponse_eq]
    exact (continuousAt_id.pow _).smul continuousAt_const
  have hzero : quarticResponse p A 0 = 0 := by rw [congrFun (trialResponse_eq p A) 0]; simp
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, ‖quarticResponse p A r‖ < δ :=
    (continuous_norm.continuousAt.comp hw).eventually (gt_mem_nhds (by simpa [hzero] using hδ))
  filter_upwards [hn',hsmall] with r hz hw'
  have e := (hx (r,0) hz).2.2.1
  change Energy (dot invOne) (pentChart (r,0) (W (r,0))) ≤
    Energy (dot invOne) (pentChart (r,0) (quarticResponse p A r))
  rw [← e]
  by_cases h' : quarticResponse p A r = W (r,0)
  · rw [h',e]
  · exact ((hx (r,0) hz).2.2.2 _ (responseStable p A r) hw' h').le

theorem branchCoefficients {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h610 : M610) (h : reducedPent invOne W P) (p A : ℝ)
    (hh : jet W 2 (1,0) = (2:ℝ) • quarticResponse p A 1) :
    ∀ n ≤ 4, coeff (alongEnergy (rawChart (branchInput W))) n = coeff (rayEnergy p A) n := by
  let U := branchInput W
  let V := trialInput p A
  have hU := branchInputSmooth h
  have hV := trialInputSmooth p A
  have mzero : criticalMode (0,0) = 0 := by simpa using congrFun modeInput_eq 0
  have U0 : U 0 = 0 := by simp [U,branchInput,mzero,show W (0,0) = 0 from h.1]
  have respzero : quarticResponse p A 0 = 0 := by
    rw [congrFun (trialResponse_eq p A) 0]
    simp
  have V0 : V 0 = 0 := by simp [V,trialInput,mzero,respzero]
  have U1 : jetPoint U 1 = criticalMode (1,0) := by
    rw [branchJet h 1 (by decide)]
    simp [firstResponseZero h]
  have V1 : jetPoint V 1 = criticalMode (1,0) := by simp [V,trialJet p A 1 (by decide)]
  have U2 : jetPoint U 2 = quarticResponse p A 1 := by
    rw [branchJet h 2 (by decide),hh]
    norm_num [Nat.factorial,smul_smul]
  have V2 : jetPoint V 2 = quarticResponse p A 1 := by simp [V,trialJet p A 2 (by decide)]
  have C := chartGap hU hV U0 V0 (U1.trans V1.symm) (U2.trans V2.symm)
  have hraw : alongEnergy (rawChart V) = rayEnergy p A := rfl
  have hS : inStableBlock (jetGap U V 3) := by
    rw [jetGap,branchJet h 3 (by decide),trialJet p A 3 (by decide)]
    simpa using stableSmul (1/((3:ℕ).factorial:ℝ)) _ (fullStableJet h 2 (1,0))
  have hT : inStableBlock (jetGap U V 4) := by
    rw [jetGap,branchJet h 4 (by decide),trialJet p A 4 (by decide)]
    simpa using stableSmul (1/((4:ℕ).factorial:ℝ)) _ (fullStableJet h 3 (1,0))
  have hStat := (h610.1 invOne invOneSpectrum).1
  have zeroStable : inStableBlock (0 : Points 7) := by simp [inStableBlock,inPentSlice,Tangent]
  have hcross := (h610.1 invOne invOneSpectrum).2 (1,0) (jetGap U V 3) hS
  have hc := (h610.1 invOne invOneSpectrum).2 (1,0) 0 zeroStable
  rw [add_zero,show secondVar invOne bipyramid (0:Points 7) = 0 by simp [secondVar,edgeD],add_zero] at hc
  intro n hn
  rw [← hraw]
  by_cases hn' : n≤2
  · exact energyGapLow (rawSmooth hU U0) (rawSmooth hV V0) C n hn'
  · have k : n=3 ∨ n=4 := by omega
    rcases k with rfl|rfl
    · rw [energyGapThree (rawSmooth hU U0) (rawSmooth hV V0) C,hStat _ hS.1.1,mul_zero,add_zero]
    · rw [energyGapFour (rawSmooth hU U0) (rawSmooth hV V0) C,
        hStat _ hT.1.1,mul_zero,add_zero,V1,hcross,hc]
      ring

end Sphere.Proofs.M613Work
