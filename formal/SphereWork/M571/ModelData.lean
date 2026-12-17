import SphereWork.M571.LayerLimit

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

def Hsign (i : Fin 2) := if i=0 then z0 else -z0
def Amod (θ : ℝ) (i : Fin 2) := if i=0 then xyz rad 0 0 else xyz (rad*Real.cos θ) (rad*Real.sin θ) 0
def Bmod (θ : ℝ) (i : Fin 2) := if i=0 then xyz 0 rad 0 else xyz (-rad*Real.sin θ) (rad*Real.cos θ) 0

lemma model_data (θ : ℝ) (i : Fin 2) :
    mean (ringShift (sqmodel θ) i) = Hsign i • zunit ∧ alt (ringShift (sqmodel θ) i)=0 ∧
    diagA (ringShift (sqmodel θ) i)=Amod θ i ∧ diagB (ringShift (sqmodel θ) i)=Bmod θ i := by
  fin_cases i <;> refine ⟨?_,?_,?_,?_⟩ <;> ext k <;> fin_cases k <;>
    simp [mean,alt,diagA,diagB,ringShift,sqmodel,Hsign,Amod,Bmod,zunit,xyz,PiLp.smul_apply,
      PiLp.add_apply,PiLp.sub_apply,PiLp.zero_apply] <;> ring

lemma radpos : 0<rad := by unfold rad;positivity
lemma mod_pp (θ : ℝ) (i : Fin 2) : pp (Amod θ i) (Amod θ i) = rad^2 := by
  fin_cases i <;> simp [pp,Amod,xyz] <;> nlinarith [Real.sin_sq_add_cos_sq θ,
    show rad^2*(Real.sin θ ^2+Real.cos θ ^2)=rad^2 by rw [Real.sin_sq_add_cos_sq,mul_one]]
lemma modz (θ : ℝ) (i : Fin 2) : Amod θ i 2 = 0 ∧ Bmod θ i 2 = 0 := by
  fin_cases i <;> simp [Amod,Bmod,xyz]

lemma dev_cont : Continuous (fun X : Points 8 => dev X zunit) := by
  unfold dev ringDev ringShift;fun_prop

lemma mod_dev (θ : ℝ) : dev (sqmodel θ) zunit=0 := by
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨_,ha,hb,hc⟩ := model_data θ i
  simp only [ring_dev,ha,hb,hc,northPair,(modz θ i).1,(modz θ i).2,norm_zero,PiLp.zero_apply]
  norm_num

def limitShadow (θ : ℝ) (i k : Fin 2) (v : E) :=
    2*((-4*Hsign i*v 2)*cross2 k (Amod θ i) (Amod θ i))/rad^2

/-- The second harmonic of the two layer directions has determinant sin(2θ). -/
lemma endgame {θ : ℝ} (ht : θ∈Ioc (0:ℝ) (Real.pi/4)) (v : Fin 2 → E)
    (ha : ∀ i, ⟪v i,Amod θ i⟫=0 ∧ ⟪v i,Bmod θ i⟫=0)
    (hs : ∀ k, limitShadow θ 0 k (v 0) + limitShadow θ 1 k (v 1)=0) :
    ∀ i, v i=0 := by
  have hsin : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have hcos : 0<Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos], by linarith [ht.2,Real.pi_pos]⟩
  have hrpos : 0<rad := radpos
  have hrad := hrpos.ne'
  have hzn := zpos.ne'
  have e := hs 1
  simp [limitShadow,Hsign,Amod,cross2,xyz] at e
  have v1z : v 1 2=0 := by
    have nz : rad * Real.cos θ * (rad * Real.sin θ) + rad * Real.sin θ * (rad * Real.cos θ) ≠ 0 := by positivity
    simpa [hzn,hrad,nz] using e
  have v0z : v 0 2=0 := by
    have e := hs 0
    simpa [limitShadow,Hsign,Amod,cross2,xyz,v1z,hzn,hrad] using e
  have hxy0 : v 0 0=0 ∧ v 0 1=0 := by
    have a := (ha 0).1;have b := (ha 0).2
    simp [inner_coord,pp,Amod,Bmod,xyz] at a b
    exact ⟨a.resolve_right hrad,b.resolve_right hrad⟩
  have hxy1 : v 1 0=0 ∧ v 1 1=0 := by
    have a := (ha 1).1;have b := (ha 1).2
    simp [inner_coord,pp,Amod,Bmod,xyz] at a b
    have s := Real.sin_sq_add_cos_sq θ
    constructor
    · apply (mul_eq_zero.mp (show rad*(v 1 0)=0 by
        linear_combination Real.cos θ*a - Real.sin θ*b - rad*(v 1 0)*s)).resolve_left hrad
    · apply (mul_eq_zero.mp (show rad*(v 1 1)=0 by
        linear_combination Real.sin θ*a + Real.cos θ*b - rad*(v 1 1)*s)).resolve_left hrad
  obtain ⟨v00,v01⟩ := hxy0;obtain ⟨v10,v11⟩ := hxy1
  intro i;fin_cases i <;> ext k <;> fin_cases k <;> assumption
end Sphere.Work.M571
