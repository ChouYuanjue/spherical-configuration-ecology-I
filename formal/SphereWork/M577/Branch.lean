import SphereWork.M577.Radial

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

/-- Data for the two classes of four points, given by squared coordinates. -/
structure Pair (u v : Vec 3) (q : ℝ) : Prop where
  qp : 0 < q
  ql : q < 1
  up : ∀ i, 0 < u i ∧ u i < 1/2
  vp : ∀ i, 0 < v i ∧ v i < 1/2
  su : ∑ i, u i = 1
  sv : ∑ i, v i = 1
  uv : ∀ i, u i * v i = q^2

namespace Branch
variable (B : Branch)

def A (p : Param) (i : Fin 3) := increment p (B.w p) i - 2
def D (p : Param) : Vec 3 := (p.1 * Real.sqrt (B.w p)) • dir p.2
def U (p : Param) (i : Fin 3) := (sumCoord p (B.w p) i + B.D p i)/2
def V (p : Param) (i : Fin 3) := (sumCoord p (B.w p) i - B.D p i)/2
def prodA (p : Param) : ℝ := ∏ i, B.A p i

private lemma pull {f : Param × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f (0,8)) :
    ContDiffAt ℝ 2 (fun p => f (p,B.w p)) 0 := by
  have h : ContDiffAt ℝ 2 f (0,B.w 0) := by rw [B.initial]; exact hf
  exact h.comp (f := fun p => (p,B.w p)) 0 (contDiffAt_id.prodMk B.smooth)

lemma A_smooth (i) : ContDiffAt ℝ 2 (fun p => B.A p i) 0 :=
  (B.pull (increment_smooth i)).sub contDiffAt_const

lemma prodA_smooth : ContDiffAt ℝ 2 B.prodA 0 := by
  unfold prodA
  simp only [Fin.prod_univ_three]
  exact ((B.A_smooth 0).mul (B.A_smooth 1)).mul (B.A_smooth 2)

lemma D_smooth (i) : ContDiffAt ℝ 2 (fun p => B.D p i) 0 := by
  simp only [D,Pi.smul_apply,smul_eq_mul]
  exact (contDiffAt_fst.mul (B.smooth.sqrt (by rw [B.initial]; norm_num))).mul
    ((dir_smooth i).contDiffAt.comp 0 contDiffAt_snd)

lemma U_smooth (i) : ContDiffAt ℝ 2 (fun p => B.U p i) 0 :=
  ((B.pull (sumCoord_smooth i)).add (B.D_smooth i)).div_const 2

lemma V_smooth (i) : ContDiffAt ℝ 2 (fun p => B.V p i) 0 :=
  ((B.pull (sumCoord_smooth i)).sub (B.D_smooth i)).div_const 2

lemma U_initial (i) : B.U 0 i = 1/3 := by
  change B.U (0,0) i = _
  norm_num [U,sumCoord_zero,D]

lemma V_initial (i) : B.V 0 i = 1/3 := by
  change B.V (0,0) i = _
  norm_num [V,sumCoord_zero,D]

lemma diff (p : Param) (i) : B.U p i - B.V p i = B.D p i := by
  unfold U V
  ring

lemma w_pos : ∀ᶠ p in 𝓝 (0:Param), 0 < B.w p :=
  B.smooth.continuousAt.eventually (lt_mem_nhds (by rw [B.initial]; norm_num))

lemma cap_pos : ∀ᶠ p in 𝓝 (0:Param), 0 < cap p.1 := by
  have c : Continuous (fun p : Param => cap p.1) := by unfold cap; fun_prop
  exact (c.tendsto 0).eventually (lt_mem_nhds (by norm_num [cap]))

private lemma sum_sq {p : Param} (hp : 0 < B.w p) (i : Fin 3) :
    sumCoord p (B.w p) i ^ 2 = 4 * cap p.1 ^ 2 + B.D p i ^ 2 := by
  rw [sumCoord,Real.sq_sqrt (by positivity),D,Pi.smul_apply,smul_eq_mul,
    mul_pow,mul_pow,Real.sq_sqrt hp.le]

lemma sum_exact {p : Param} (hp : 0 < B.w p) (hq : 0 < cap p.1) (i : Fin 3) :
    B.U p i + B.V p i - 2/3 = p.1^2 * B.A p i := by
  have pos : 0 < sumCoord p (B.w p) i + 2 * cap p.1 :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  have h : (sumCoord p (B.w p) i - 2 * cap p.1) *
      (sumCoord p (B.w p) i + 2 * cap p.1) = p.1^2 * (B.w p * dir p.2 i ^ 2) := by
    have e := B.sum_sq hp i
    rw [D,Pi.smul_apply,smul_eq_mul,mul_pow,mul_pow,Real.sq_sqrt hp.le] at e
    linarith only [e]
  have e : sumCoord p (B.w p) i - 2 * cap p.1 = p.1^2 * increment p (B.w p) i := by
    rw [increment,← mul_div_assoc]
    exact (eq_div_iff pos.ne').mpr h
  unfold cap at e
  unfold U V A
  linarith only [e]

lemma pair : ∀ᶠ p in 𝓝 (0:Param), Pair (B.U p) (B.V p) (cap p.1) := by
  have up : ∀ᶠ p in 𝓝 (0:Param), ∀ i, 0 < B.U p i ∧ B.U p i < 1/2 := by
    apply eventually_all.mpr
    intro i
    exact (B.U_smooth i).continuousAt.eventually
      (Ioo_mem_nhds (by norm_num [B.U_initial]) (by norm_num [B.U_initial]))
  have vp : ∀ᶠ p in 𝓝 (0:Param), ∀ i, 0 < B.V p i ∧ B.V p i < 1/2 := by
    apply eventually_all.mpr
    intro i
    exact (B.V_smooth i).continuousAt.eventually
      (Ioo_mem_nhds (by norm_num [B.V_initial]) (by norm_num [B.V_initial]))
  filter_upwards [B.w_pos,cap_pos,B.graph,up,vp] with p hp hq hg hu hv
  have sp : (∑ i, B.U p i) + ∑ i, B.V p i = 2 := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => B.sum_exact hp hq i)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,A,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    change 4/3 * ∑ i, increment p (B.w p) i = 8 at hg
    have eq : ∑ i, increment p (B.w p) i = 6 := by linarith only [hg]
    rw [eq] at hs
    norm_num at hs
    linarith only [hs]
  have sm : (∑ i, B.U p i) - ∑ i, B.V p i = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [B.diff,D,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,dir_zero,mul_zero]
  refine ⟨hq,by unfold cap; nlinarith [sq_nonneg p.1],hu,hv,by linarith,by linarith,?_⟩
  intro i
  unfold U V
  linarith only [B.sum_sq hp i]

end Branch

end Sphere.Proofs.M577Work
