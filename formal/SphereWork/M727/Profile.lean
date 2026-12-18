import SphereWork.M727.Vertical
import Mathlib.Data.Fin.Tuple.Sort
open Real
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs.M727Data
open Sphere.Tasks M727Geometry
noncomputable section
set_option maxHeartbeats 1000000

def reps (L A : Fin 5 → ℝ) : Set E :=
  {p | ∃ i : Fin 5, p=polar (sin (L i)) (A i) ∨ p=polar (-sin (L i)) (A i)}

theorem polarFlip (z a : ℝ) : flipZ (polar z a)=polar (-z) a := by
  unfold polar
  rw [flipXYZ]
  simp [rimRadius]

theorem polarUnit {p : E} (hu : ‖p‖=1) : p=polar (p 2) (arg p) := by
  have h := (polarData p).2.2.2
  have hr : √(1-(p 2)^2)=rho p := by
    have hh := radius p
    have : 1-(p 2)^2=(rho p)^2 := by rw [hu] at hh;nlinarith
    rw [this,Real.sqrt_sq (show 0 ≤ rho p from norm_nonneg _)]
  rw [polar,hr];exact h

theorem dimsets {X : Points 8} {Q : O} {w : E} (hx : Configuration X) (hm : Mirror X w)
    (hq : Q w=mirrorNormal) (hc : (fixed X w).ncard=2) :
    ∃ v : Fin 5 → E, Function.Injective v ∧
      (∀ i, v i ∈ cloud X Q) ∧
      (∀ i : Fin 5, (v i) 2=0 ↔ i=0 ∨ i=1) ∧
      (∀ i : Fin 5, 0≤(v i) 2) ∧
      cloud X Q = Set.range v ∪ flipZ '' Set.range v := by
  classical
  let C := cloud X Q
  obtain ⟨hdec,hf,hp⟩ := decompose hx hm hq
  have hr2 : (rim C).ncard=2 := hf.trans hc
  have ht3 : (topSide C).ncard=3 := by change (rim C).ncard+2*(topSide C).ncard=8 at hp;omega
  obtain ⟨a,b,hab,habset⟩ := Set.ncard_eq_two.mp hr2
  obtain ⟨p,q,r,hpq,hpr,hqr,hpqr⟩ := Set.ncard_eq_three.mp ht3
  have hR : ∀ x,x ∈ ({a,b}:Set E) → x∈C ∧ x 2=0 := fun x h => show x∈rim C from habset.symm ▸ h
  have hT : ∀ x,x ∈ ({p,q,r}:Set E) → x∈C ∧ 0<x 2 := fun x h => show x∈topSide C from hpqr.symm ▸ h
  obtain ⟨ha,ha0⟩ := hR a (by simp)
  obtain ⟨hb,hb0⟩ := hR b (by simp)
  obtain ⟨hp',hp0⟩ := hT p (by simp)
  obtain ⟨hq',hq0⟩ := hT q (by simp)
  obtain ⟨hr',hr0⟩ := hT r (by simp)
  let v : Fin 5 → E := ![a,b,p,q,r]
  have dd {x y : E} (hx : x 2=0) (hy : 0<y 2) : x≠y := fun e => by subst y; linarith
  have hu : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v,hab,hab.symm,hpq,hpq.symm,hpr,hpr.symm,hqr,hqr.symm,
      dd ha0 hp0,dd ha0 hq0,dd ha0 hr0,dd hb0 hp0,dd hb0 hq0,dd hb0 hr0,
      (dd ha0 hp0).symm,(dd ha0 hq0).symm,(dd ha0 hr0).symm,
      (dd hb0 hp0).symm,(dd hb0 hq0).symm,(dd hb0 hr0).symm]
  refine ⟨v,hu,?_,?_,?_,?_⟩
  · intro i;fin_cases i <;> first | exact ha | exact hb | exact hp' | exact hq' | exact hr'
  · intro i;fin_cases i <;> simp [v,ha0,hb0,hp0.ne',hq0.ne',hr0.ne']
  · intro i;fin_cases i <;> simp [v,ha0,hb0,hp0.le,hq0.le,hr0.le]
  · have hva : Set.range v = ({a,b}:Set E) ∪ {p,q,r} := by
      ext x;simp [v,Set.mem_range,Fin.exists_fin_succ,or_assoc,or_left_comm,or_comm,eq_comm]
    rw [hva,Set.image_union]
    have hrim : flipZ '' ({a,b}:Set E)={a,b} := by
      simp [Set.image_insert_eq,(flipFix _).2 ha0,(flipFix _).2 hb0]
    rw [hrim]
    change C=_
    rw [show C=rim C ∪ (topSide C ∪ flipZ '' topSide C) from hdec,habset,hpqr]
    ext x
    simp only [Set.mem_union]
    tauto

theorem profile {X : Points 8} {Q : O} {w : E} (hx : Configuration X) (hm : Mirror X w)
    (hq : Q w=mirrorNormal) (hc : (fixed X w).ncard=2) (hmax : MaxLt X 0.53) (hfront : meanBelow X 3 0.465) :
    ∃ (L A : Fin 5 → ℝ) (p q : Fin 5),
      p≠q ∧ Monotone A ∧ (∀ i, A i∈Set.Ico (0:ℝ) (2*π)) ∧
      (∀ i, L i=0 ↔ i=p ∨ i=q) ∧
      (∀ i, L i≠0 → L i ∈ Set.Ico ((1034:ℝ)/1024/2) (π/2)) ∧
      (∀ i j, i≠j → L i=0 → L j=0 → cos (A i-A j)<0.53) ∧
      cloud X Q=reps L A := by
  classical
  obtain ⟨v,hi,hv,hf,hz,hcloud⟩ := dimsets hx hm hq hc
  let a := fun i => arg (v i)
  let l := fun i => arccos (rho (v i))
  have hunit i := cloud_unit hx (hv i)
  have hb i := radUnit (hunit i)
  have hang i : l i ∈ Set.Icc (0:ℝ) (π/2) :=
    ⟨arccos_nonneg _,arccos_le_pi_div_two.mpr (hb i).1.1⟩
  have hs i : sin (l i)=(v i) 2 := by
    rw [show l i=arccos (rho (v i)) from rfl,sin_arccos]
    have h := (hb i).2
    rw [←h,Real.sqrt_sq (hz i)]
  have hzero i : l i=0 ↔ i=0 ∨ i=1 := by
    rw [←hf,←hs]
    constructor
    · intro h;simp [h]
    · intro h
      by_contra! hn
      exact (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (hang i).1 (Ne.symm hn))
        (by linarith [(hang i).2,Real.pi_pos])).ne' h
  have hlat i (hi : l i≠0) : l i ∈ Set.Ico ((1034:ℝ)/1024/2) (π/2) := by
    have hn : 0 < (v i) 2 := lt_of_le_of_ne (hz i) (fun e => hi ((hzero i).2 ((hf i).1 e.symm)))
    have hp : v i ∈ topSide (cloud X Q) := ⟨hv i,hn⟩
    refine ⟨?_,Real.arccos_lt_pi_div_two.mpr (M727Vertical.noPole hx hm hq hc hmax hfront _ hp)⟩
    have hn' : flipZ (v i) ∈ cloud X Q := hcloud.symm ▸ Or.inr ⟨v i,Set.mem_range_self i,rfl⟩
    have := pairAngle hx hmax hp hn'
    change _ ≤ arccos _
    linarith
  let σ := Tuple.sort a
  refine ⟨l ∘ σ,a ∘ σ,σ.symm 0,σ.symm 1,σ.symm.injective.ne (by decide),Tuple.monotone_sort a,
    fun i => ⟨(polarData _).2.1,(polarData _).2.2.1⟩,?_,fun i => hlat (σ i),?_,?_⟩
  · intro i
    change l (σ i)=0 ↔ _
    rw [hzero]
    simp [Equiv.eq_symm_apply]
  · intro i j hij hzi hzj
    have hpi : v (σ i) 2=0 := (hf _).2 ((hzero _).1 hzi)
    have hpj : v (σ j) 2=0 := (hf _).2 ((hzero _).1 hzj)
    have hi' := circleOf (hunit (σ i)) hpi
    have hj' := circleOf (hunit (σ j)) hpj
    have hd := cap hmax (hv (σ j)) (hv (σ i)) (hi.ne (σ.injective.ne hij.symm))
    rw [←hi',←hj',circleDot] at hd
    exact hd
  · rw [hcloud]
    ext x
    constructor
    · rintro (⟨i,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
      · refine ⟨σ.symm i,Or.inl ?_⟩
        simpa [Function.comp_apply,hs,a] using polarUnit (hunit i)
      · refine ⟨σ.symm i,Or.inr ?_⟩
        simp only [Function.comp_apply,Equiv.apply_symm_apply,hs,a]
        simpa only [polarFlip] using congrArg flipZ (polarUnit (hunit i))
    · rintro ⟨i,h|h⟩
      · left;refine ⟨σ i,?_⟩
        rw [h];simpa [Function.comp_apply,hs,a] using polarUnit (hunit (σ i))
      · right;refine ⟨v (σ i),Set.mem_range_self _,?_⟩
        rw [h]
        simpa [Function.comp_apply,hs,a,polarFlip] using congrArg flipZ (polarUnit (hunit (σ i)))
end
end Sphere.Proofs.M727Data
