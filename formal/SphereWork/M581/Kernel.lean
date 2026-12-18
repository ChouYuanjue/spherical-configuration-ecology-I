import SphereWork.M581.ConstraintMap
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks Filter Module
open scoped Topology BigOperators RealInnerProductSpace

noncomputable section

/- The coordinate spin map follows the formulation in ChouYuanjue's M857
   (6b0f92b4, CC BY-NC 4.0). Two nonparallel points suffice for injectivity. -/
def spin (w : E) : E →ₗ[ℝ] E where
  toFun x := xyz (w 1*x 2 - w 2*x 1) (w 2*x 0 - w 0*x 2) (w 0*x 1 - w 1*x 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

theorem spin_skew (w x y : E) : ⟪spin w x,y⟫ + ⟪x,spin w y⟫ = 0 := by
  simp [spin,xyz,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def spinVel (X : Points 8) : E →ₗ[ℝ] Points 8 where
  toFun w i := spin w (X i)
  map_add' x y := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring
  map_smul' a v := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring

private theorem axis_of_spin_zero {w x : E} (hx : ‖x‖ = 1) (h : spin w x = 0) :
    w = ⟪x,w⟫ • x := by
  have hh : spin x (spin w x) = ⟪x,x⟫ • w - ⟪x,w⟫ • x := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz,Fin.sum_univ_succ] <;> ring
  rw [h,map_zero,real_inner_self_eq_norm_sq,hx,one_pow,one_smul] at hh
  exact sub_eq_zero.mp hh.symm

private theorem spinVel_inj {X : Points 8} (hx : UnitPoints X)
    (i j : Fin 8) (hij : |⟪X i,X j⟫| < 1) : Function.Injective (spinVel X) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).2
  intro w hw
  have hz := LinearMap.mem_ker.mp hw
  have hi := axis_of_spin_zero (hx i) (show spin w (X i) = 0 from congrFun hz i)
  have hj := axis_of_spin_zero (hx j) (show spin w (X j) = 0 from congrFun hz j)
  have he₁ : ⟪X i,w⟫ = ⟪X j,w⟫ * ⟪X i,X j⟫ :=
    (congrArg (fun z : E => ⟪X i,z⟫) hj).trans (real_inner_smul_right _ _ _)
  have he₂ : ⟪X j,w⟫ = ⟪X i,w⟫ * ⟪X i,X j⟫ := by
    have ha := congrArg (fun z : E => ⟪X j,z⟫) hi
    simpa only [real_inner_smul_right,real_inner_comm (X i) (X j)] using ha
  have hs : 0 < 1 - ⟪X i,X j⟫^2 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hij
    nlinarith only [mul_pos (sub_pos.mpr hu) (show 0 < 1+⟪X i,X j⟫ by linarith)]
  have he : ⟪X i,w⟫ * (1 - ⟪X i,X j⟫^2) = 0 := by
    rw [he₂] at he₁
    linear_combination he₁
  have hw0 := (mul_eq_zero.mp he).resolve_right hs.ne'
  rw [hi,hw0,zero_smul]

def contactKernel (X : Points 8) (q : ℝ) : Submodule ℝ (Points 8) :=
  (activeMap X q).ker.map (constraintMap X).ker.subtype

theorem mem_contactKernel {X v : Points 8} {q : ℝ} :
    v ∈ contactKernel X q ↔ Tangent X v ∧ Centered v ∧
      ∀ e ∈ activeAt X q, edgeD X v e.1 e.2 = 0 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h := (constraint_ker X z.val).1 z.property
    exact ⟨h.1,h.2,fun e he => congrFun (LinearMap.mem_ker.mp hz) ⟨e,he⟩⟩
  · rintro ⟨ht,hc,he⟩
    refine ⟨⟨v,(constraint_ker X v).2 ⟨ht,hc⟩⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext e
    exact he e.val e.property

private theorem spin_mem {X : Points 8} (hc : Centered X) (q : ℝ) (w : E) :
    spinVel X w ∈ contactKernel X q := by
  apply mem_contactKernel.mpr
  refine ⟨?_,?_,fun e _ => spin_skew w (X e.1) (X e.2)⟩
  · intro i
    change ⟪X i,spin w (X i)⟫ = 0
    have hh := spin_skew w (X i) (X i)
    rw [real_inner_comm (X i) (spin w (X i))] at hh
    linarith
  · change (∑ i, spin w (X i)) = 0
    rw [← map_sum,show ∑ i, X i = 0 from hc,map_zero]

theorem kernel_decompose {X u : Points 8} {q : ℝ} (hx : UnitPoints X) (hc : Centered X)
    (hq : 0 < q) (hql : q < 1) (hn : (activeAt X q).ncard = 12)
    (hrank : centeredContactRank X q = 9)
    (hu : u ∈ contactKernel X q) (hu' : ¬Rotational X u)
    {v : Points 8} (hv : v ∈ contactKernel X q) (hv' : ¬Rotational X v) :
    ∃ (c : ℝ) (w : E), c ≠ 0 ∧ v = c • u + spinVel X w := by
  have hn' : (activeAt X q).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty] at hn
    contradiction
  obtain ⟨⟨i,j⟩,hij,hg⟩ := hn'
  have hsep : |⟪X i,X j⟫| < 1 := by
    change ⟪X i,X j⟫ = q at hg
    rwa [hg,abs_of_pos hq]
  have hdim : finrank ℝ (contactKernel X q) = 4 := by
    have he := (Submodule.equivMapOfInjective _ (constraintMap X).ker.subtype_injective
      (activeMap X q).ker).finrank_eq
    rw [contactKernel,← he]
    have h := (activeMap X q).finrank_range_add_finrank_ker
    rw [← officialRank_eq_range,hrank,
      constraint_dim X (constraint_surjective X hx i j hij.ne hsep)] at h
    omega
  let L : ℝ × E →ₗ[ℝ] Points 8 :=
    (LinearMap.id.smulRight u).coprod (spinVel X)
  have Lapp (p : ℝ × E) : L p = p.1 • u + spinVel X p.2 := rfl
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).2
    rintro ⟨c,w⟩ hp
    have h : c • u + spinVel X w = 0 := LinearMap.mem_ker.mp hp
    by_cases hc0 : c = 0
    · rw [hc0,zero_smul,zero_add] at h
      have hw := spinVel_inj hx i j hsep (h.trans (map_zero (spinVel X)).symm)
      exact Prod.ext hc0 hw
    · exfalso
      apply hu'
      have he : spinVel X ((-c⁻¹) • w) = u := by
        rw [map_smul,eq_neg_of_add_eq_zero_right h,smul_neg,neg_smul,neg_neg,inv_smul_smul₀ hc0]
      exact ⟨spin ((-c⁻¹) • w),spin_skew _,fun k => (congrFun he k).symm⟩
  have hle : L.range ≤ contactKernel X q := by
    rintro _ ⟨p,rfl⟩
    rw [Lapp]
    exact (contactKernel X q).add_mem ((contactKernel X q).smul_mem _ hu) (spin_mem hc q p.2)
  have he : L.range = contactKernel X q := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [LinearMap.finrank_range_of_inj inj,hdim,finrank_prod,Module.finrank_self,
      finrank_euclideanSpace_fin]
  rw [← he] at hv
  obtain ⟨⟨c,w⟩,hcw⟩ := hv
  change c • u + spinVel X w = v at hcw
  refine ⟨c,w,?_,hcw.symm⟩
  intro hc0
  rw [hc0,zero_smul,zero_add] at hcw
  exact hv' ⟨spin w,spin_skew w,fun k => (congrFun hcw k).symm⟩

end
end Sphere.Proofs.M581Work
