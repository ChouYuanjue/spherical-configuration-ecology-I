import SphereWork.M613.Branch
import SphereWork.M613.EnergyJet

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Filter
open scoped BigOperators RealInnerProductSpace Topology

private theorem trialCoordAnalytic (p A : ℝ) (i : Fin 7) (j : Fin 3) :
    AnalyticAt ℝ (fun r => ray p A r i j) 0 := by
  simp_rw [rayChart]
  generalize bipyramid i j = b
  generalize criticalMode (1,0) i j = c
  generalize quarticResponse p A 1 i j = d
  generalize (qdot (qh i) (qh i)).real = l
  generalize (qdot (qk p A i) (qk p A i)).real = m
  have ha : AnalyticAt ℝ (fun r : ℝ => (1-l*r^2-m*r^4)*b+2*r*c+2*r^2*d) 0 := by fun_prop
  have hb : AnalyticAt ℝ (fun r : ℝ => 1+l*r^2+m*r^4) 0 := by fun_prop
  exact ha.div hb (by norm_num)

private theorem trialZero (p A : ℝ) : ray p A 0 = bipyramid := by
  funext i
  apply PiLp.ext
  intro j
  rw [rayChart]
  norm_num [chartRational]

private theorem trialAnalytic (p A : ℝ) : AnalyticAt ℝ (rayEnergy p A) 0 := by
  unfold rayEnergy Energy dot invOne
  simp only [one_div]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j hj
  have a (k : Fin 3) : AnalyticAt ℝ (fun r => ray p A r i k * ray p A r j k) 0 :=
    (trialCoordAnalytic p A i k).mul (trialCoordAnalytic p A j k)
  have b : AnalyticAt ℝ (fun r => ⟪ray p A r i,ray p A r j⟫) 0 := by
    simp_rw [dotCoordinates]
    exact ((a 0).add (a 1)).add (a 2)
  exact (analyticAt_const.sub b).inv (by simpa [trialZero] using baseDenNe i j (Finset.mem_filter.mp hj).2)

private theorem branchEnergyAnalytic {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) : AnalyticAt ℝ (alongEnergy (rawChart (branchInput W))) 0 := by
  have hp : AnalyticAt ℝ (P ∘ invariantRay) 0 :=
    AnalyticAt.comp_of_eq (g := P) (f := invariantRay) h.2.2.1 invariantRay_analytic
      (by simp [invariantRay])
  exact hp.congr (branchNear h).symm

theorem quarticEnergy_complete (p A : ℝ) : quarticEnergy p A = 720/13 +
    30*(p+45/26)^2+12*(A+25/13)^2+10*((p+45/26)-(A+25/13))^2 := by
  unfold quarticEnergy
  ring

private theorem uniqueQuartic (p A : ℝ) (h : quarticEnergy p A ≤ quarticEnergy (-45/26) (-25/13)) :
    p = -45/26 ∧ A = -25/13 := by
  rw [quarticEnergy_complete p A, quarticEnergy_complete (-45/26) (-25/13)] at h
  norm_num at h
  have ha := sq_nonneg (p+45/26)
  have hb := sq_nonneg (A+25/13)
  have hc := sq_nonneg ((p+45/26)-(A+25/13))
  have ha' : (p+45/26)^2 = 0 := le_antisymm (by linarith [ha,hb,hc]) ha
  have hb' : (A+25/13)^2 = 0 := le_antisymm (by linarith [ha,hb,hc]) hb
  have ha'' := mul_self_eq_zero.mp (by simpa only [pow_two] using ha')
  have hb'' := mul_self_eq_zero.mp (by simpa only [pow_two] using hb')
  constructor <;> linarith

theorem responseOptimum {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h610 : M610) (h : reducedPent invOne W P) :
    radialDer P 2 = 1440/13 ∧
      ∀ i : Fin 7, ∀ j : Fin 3,
        iteratedDeriv 2 (fun r : ℝ => W (r,0) i j) 0 =
          2*quarticResponse (-45/26) (-25/13) 1 i j := by
  obtain ⟨p,A,jetform⟩ := secondResponseForm h
  have hmatch := branchCoefficients h610 h p A jetform
  let f := alongEnergy (rawChart (branchInput W))
  let v := rayEnergy (-45/26) (-25/13)
  have hf : AnalyticAt ℝ f 0 := branchEnergyAnalytic h
  have hv : AnalyticAt ℝ v 0 := trialAnalytic _ _
  have hh : ∀ᶠ r in 𝓝 (0:ℝ), 0 ≤ v r-f r :=
    (localCompare h (-45/26) (-25/13)).mono (fun r hr => sub_nonneg.mpr hr)
  have hlo (n : ℕ) (hn : n < 4) : coeff (fun r => v r-f r) n = 0 := by
    have e : coeff f n = coeff (rayEnergy p A) n := hmatch n (by omega)
    rw [coeff_sub hv.contDiffAt hf.contDiffAt n (by omega),e]
    unfold v
    rw [rayCoeff_exact _ _ n (by omega),rayCoeff_exact _ _ n (by omega)]
    simp [if_neg (Nat.ne_of_lt hn)]
  have H := nonnegFourth (hv.sub hf) hlo hh
  change 0 ≤ coeff (fun r => v r - f r) 4 at H
  have eh : coeff f 4 = coeff (rayEnergy p A) 4 := hmatch 4 (by decide)
  rw [coeff_sub hv.contDiffAt hf.contDiffAt 4 (by decide),eh] at H
  unfold v at H
  rw [rayCoeff_exact _ _ 4 (by decide),rayCoeff_exact _ _ 4 (by decide)] at H
  norm_num at H
  obtain ⟨hp,hA⟩ := uniqueQuartic p A (by linarith)
  rw [hp,hA] at jetform
  refine ⟨?_,?_⟩
  · have z := coeff_congr (branchNear h) 4
    rw [radialReadout P h.2.2.1,branchCoefficients h610 h _ _ jetform 4 (by decide),
      rayCoeff_exact _ _ 4 (by decide)] at z
    norm_num [quarticEnergy] at z
    linarith
  · intro i j
    have e := WCoordLine h 2 (1,0) i j
    have H : (fun r : ℝ => W (r • ((1,0):ℝ × ℝ)) i j) = fun r => W (r,0) i j := by
      funext r
      simp
    rw [H,jetform] at e
    simpa [Pi.smul_apply,PiLp.smul_apply,smul_eq_mul] using e

end Sphere.Proofs.M613Work
