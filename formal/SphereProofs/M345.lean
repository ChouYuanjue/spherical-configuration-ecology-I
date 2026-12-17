import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M345Aux

variable {X : Points 8} {Y Z : Points 4} {h : ℝ}

lemma radii {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hx : capped8 X) (hl : normalizedFour X Y Z h) (i : Fin 4) :
    ‖Y i‖ = Real.sqrt 3 := by
  obtain ⟨⟨σ,hy,_⟩,_,_⟩ := hl
  rw [hy,norm_smul,hx.1.1.2,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_one]

lemma exchange {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : normalizedFour X Y Z h) : normalizedFour X Z Y h := by
  obtain ⟨⟨σ,hy,hz⟩,hh,hc⟩ := hl
  let ρ : Equiv.Perm (Fin 8) :=
    (finSumFinEquiv (m := 4) (n := 4)).symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine ⟨⟨ρ.trans σ,?_,?_⟩,by rwa [hc,norm_neg],by rw [hc,neg_neg]⟩
  · intro i
    dsimp only [ρ,Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact hz i
  · intro i
    dsimp only [ρ,Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact hy i

lemma energy4 (hy : ∀ i, ‖Y i‖ = Real.sqrt 3) :
    ‖center4 Y‖^2 + ∑ i,aLen Y i = 3 := by
  have he (i : Fin 4) : ⟪Y i,Y i⟫ = 3 := by
    rw [real_inner_self_eq_norm_sq,hy,Real.sq_sqrt (by norm_num)]
  simp only [aLen,← real_inner_self_eq_norm_sq,center4,axis4,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  norm_num [signs4,he,hy]
  ring

def project (c u : E) := u - (⟪c,u⟫ / ‖c‖^2) • c

lemma project_norm (c u : E) (_hc : 0 < ‖c‖^2) :
    ‖project c u‖^2 = ‖u‖^2 - ⟪c,u⟫^2 / ‖c‖^2 := by
  rw [project,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,real_inner_comm c u]
  field_simp
  ring

lemma flat_sum (hx : capped8 X) (hl : normalizedFour X Y Z h) (hh : 0 < h) :
    ∑ i,‖flat4 Y i‖^2 = (3-h) - betaSum Y / h := by
  have he (i : Fin 3) : ‖flat4 Y i‖^2 = aLen Y i - beta4 Y i ^ 2 / h := by
    have hp := project_norm (center4 Y) (axis4 Y i) (hl.2.1.symm ▸ hh)
    rw [hl.2.1] at hp
    exact hp
  simp only [he,Finset.sum_sub_distrib,betaSum,Finset.sum_div]
  have h₁ := energy4 (radii hx hl)
  rw [hl.2.1] at h₁
  linarith

lemma paired {c u v : E} {s : ℝ} (hs : Sign s) (hc : 0 < ‖c‖^2)
    (hb : |⟪u,v⟫| ≤ 2*h-(‖u‖^2+‖v‖^2)/2) :
    2*(‖project c u‖^2+‖project (-c) v‖^2) - 4*h ≤
      ‖project c u - s • project (-c) v‖^2 := by
  have he : project c u + s • project (-c) v = project c (u+s • v) := by
    unfold project
    rw [norm_neg,inner_neg_left,inner_add_right,real_inner_smul_right,
      add_div,neg_div,mul_div_assoc]
    module
  have hs' : ‖s • project (-c) v‖^2 = ‖project (-c) v‖^2 := by
    rcases hs with rfl|rfl <;> simp
  have hb' : ‖u+s • v‖^2 ≤ 4*h := by
    rcases abs_le.mp hb with ⟨h₁,h₂⟩
    rcases hs with rfl|rfl <;> simp [norm_add_sq_real,inner_neg_right] <;>
      linarith
  have hp : ‖project c u + s • project (-c) v‖^2 ≤ 4*h := by
    rw [he,project_norm _ _ hc]
    exact (sub_le_self _ (div_nonneg (sq_nonneg _) hc.le)).trans hb'
  rw [norm_add_sq_real,hs'] at hp
  rw [norm_sub_sq_real,hs']
  linarith
end M345Aux

open M345Aux

theorem verifiedM345 (hM343 : M343) (hM344 : M344) (hM336 : M336) (hM338 : M338) : M345 := by
  intro X h hx hb hd
  obtain ⟨Y,Z,hl,_⟩ := hM336 X h hx hb
  have hn := hl.2.2.1
  have hh : 0 < h := by linarith [hd.2]
  have hs : smallLayers X Y Z h := ⟨hx,hn,hl.2.2.2.1,hl.2.2.2.2,hd⟩
  have hshort := (hM343 X Y Z h hs).2.2
  obtain ⟨π,s,hsg,hsmall⟩ := hM344 X Y Z h hs
  have hme := hM338 X Y Z h hl
  have htot : (∑ i,‖flat4 Y i‖^2) + (∑ i,‖flat4 Z i‖^2) = 4 := by
    rw [flat_sum hx hn hh,flat_sum hx (exchange hn) hh]
    have he : (betaSum Y + betaSum Z) / h = 2*(1-h) := by
      rw [hme.1,mul_div_cancel_right₀ _ hh.ne']
    rw [add_div] at he
    linarith
  have hlower (i : Fin 2) :
      2*(‖flat4 Y (Fin.castSucc i)‖^2+‖flat4 Z (Fin.castSucc (π i))‖^2) - 4*h ≤
        ‖flat4 Y (Fin.castSucc i) - s i • flat4 Z (Fin.castSucc (π i))‖^2 := by
    let j := Fin.castSucc i
    let k := Fin.castSucc (π i)
    change 2*(‖project (center4 Y) (axis4 Y j)‖^2+‖project (center4 Z) (axis4 Z k)‖^2)
        - 4*h ≤ ‖project (center4 Y) (axis4 Y j) - s i • project (center4 Z) (axis4 Z k)‖^2
    rw [hn.2.2]
    exact paired (hsg i) (by rwa [hn.2.1]) (hme.2.2.1 j k)
  have hm := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlower i)).trans_lt hsmall
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Equiv.sum_comp π (fun i : Fin 2 => ‖flat4 Z (Fin.castSucc i)‖^2)] at hm
  norm_num [Fin.sum_univ_succ] at htot hm
  nlinarith [hd.1,hd.2,mul_le_mul_of_nonneg_left hd.2 hd.1.le]

end Sphere.Proofs
