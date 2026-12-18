import SphereWork.M582.Locate
import SphereWork.M582.Pairs

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {X Y : Points 8} {q ε : ℝ}

def rate (ε : ℝ) := ε^((7:ℝ)/4)

lemma rate_small : smallPath rate := by
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine ⟨ev.mono (fun _ h => (Real.rpow_pos_of_pos h _).le),?_⟩
  have e : Tendsto (fun x : ℝ => x^((1:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
    have c := Real.continuousAt_rpow_const 0 ((1:ℝ)/2) (Or.inr (by norm_num))
    simpa using (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  refine e.congr' ?_
  filter_upwards [ev] with x hx
  change x^((1:ℝ)/2) = (x^((7:ℝ)/4))^2 / x^3
  rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hx.le,← Real.rpow_natCast x 3,
    ← Real.rpow_sub hx]
  norm_num

lemma atom_reg (ε : ℝ) : ContDiff ℝ 3 (leftAtom ε) := by
  unfold leftAtom; dsimp; fun_prop

private lemma linear_total (cx : Configuration X) (sx : Centered X) :
    pairs (fun i j => ⟪X i,X j⟫) = -4 := by
  have d := twice (fun i j => ⟪X i,X j⟫) (fun i j => real_inner_comm _ _)
  have e (i j) : (if i = j then 0 else ⟪X i,X j⟫) =
      ⟪X i,X j⟫ - (if i = j then (1:ℝ) else 0) := by
    by_cases h : i = j
    · subst j
      rw [real_inner_self_eq_norm_sq,cx.2 i]
      simp
    · simp [h]
  simp only [e,Finset.sum_sub_distrib,← inner_sum,show (∑ i, X i) = 0 from sx,
    inner_zero_right] at d
  norm_num at d
  linarith

lemma atom_offset (he : 0 < ε) (cx : Configuration X) (sx : Centered X) :
    Energy (dot (leftAtom ε)) X = Energy (dot (thresholdPot (rate ε))) X +
      2/(rate ε)^2 * (pairs (fun _ _ : Fin 8 => (1:ℝ)) + rate ε * (-4)) := by
  let s := rate ε
  have sp : 0 < s := Real.rpow_pos_of_pos he _
  have e (t : ℝ) : leftAtom ε t = thresholdPot s t + 2/s^2 * (1+s*t) := by
    unfold thresholdPot
    rw [ite_eq_right sp.ne']
    change 2/s^2 * Real.exp (s*t) = _
    ring
  rw [← linear_total cx sx]
  simp only [Energy,dot,e,pairs,Finset.mul_sum,Finset.sum_add_distrib,s,mul_add]

lemma capped_of_min (he : 0 < ε) (hi : q < 1)
    (m : centerCapMin (rate ε) q X)
    (u : ∀ Y, centerCapMin (rate ε) q Y → shape X = shape Y) :
    Capped (leftAtom ε) q X := by
  have a := m.1
  refine ⟨hi,a,?_,?_⟩
  · intro Y cy
    rw [atom_offset he a.1 a.2.1,atom_offset he cy.1 cy.2.1]
    exact add_le_add (m.2 _ cy) le_rfl
  intro Y cy le
  rw [atom_offset he cy.1 cy.2.1,atom_offset he a.1 a.2.1] at le
  exact u Y ⟨cy,fun Z cz => (le_of_add_le_add_right le).trans (m.2 Z cz)⟩

end Sphere.Proofs.M582Work
