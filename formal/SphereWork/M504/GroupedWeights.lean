import SphereWork.M504.BranchHessian
import SphereWork.M504.Rank

noncomputable section
open Module
open scoped Topology BigOperators RealInnerProductSpace

namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n k m r : ℕ}

def groupedLinear (X : Points n) : Points n →ₗ[ℝ] (ℝ → ℝ) where
  toFun v := groupedD X v
  map_add' v w := by
    funext t
    simp [groupedD,edgeD,Pi.add_apply,inner_add_left,inner_add_right,Finset.sum_add_distrib] <;> ring
  map_smul' a v := by
    funext t
    simp [groupedD,edgeD,Pi.smul_apply,real_inner_smul_right,real_inner_smul_left,
      Finset.mul_sum,mul_add]

theorem grouped_rot_zero (X : Points n) (A : skewSpace) :
    groupedLinear X (evalSkew X A) = 0 := by
  funext t
  change groupedD X (evalSkew X A) t = 0
  unfold groupedD
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  exact A.property (X i) (X j)

private theorem edge_rank_normal {X : Points n} (hR : FullRank X) (he : EdgeRank X r) :
    ∃ v : Fin r → normalSpace X,
      LinearIndependent ℝ (fun i => groupedLinear X (v i).val) := by
  obtain ⟨p,hpt,hLI⟩ := he
  let u (i : Fin r) : tangentSpace X := ⟨p i,mem_tangentSpace.mpr (hpt i)⟩
  let d (i : Fin r) := (tangentIso hR).symm (u i)
  let v (i : Fin r) := (d i).2
  have hd (i : Fin r) : evalSkew X (d i).1 + (v i).val = p i :=
    congrArg Subtype.val ((tangentIso hR).apply_symm_apply (u i))
  have hg (i : Fin r) : groupedLinear X (v i).val = groupedD X (p i) := by
    have hh := congrArg (groupedLinear X) (hd i)
    rw [map_add,grouped_rot_zero,zero_add] at hh
    exact hh
  refine ⟨v,?_⟩
  rw [show (fun i => groupedLinear X (v i).val) = (fun i => groupedD X (p i)) from funext hg]
  exact hLI

def nodeFirst (X : Points n) (i : Fin m) : Module.Dual ℝ (normalSpace X) where
  toFun v := firstVar (expPot (nodes m i)) X v.val
  map_add' v w := by
    change firstVar _ X (v.val+w.val) = firstVar _ X v.val + firstVar _ X w.val
    simp [firstVar,edgeD,Pi.add_apply,inner_add_left,inner_add_right,Finset.sum_add_distrib,mul_add] <;> ring
  map_smul' c v := by
    change firstVar _ X (c • v.val) = c*firstVar _ X v.val
    simp [firstVar,edgeD,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
      ← Finset.mul_sum, ← mul_add,mul_left_comm]

def weightsLinear (X : Points n) : Vec m →ₗ[ℝ] Module.Dual ℝ (normalSpace X) where
  toFun z := ∑ i, z i • nodeFirst X i
  map_add' z t := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c z := by simp [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

def weightsCLM (X : Points n) : Vec m →L[ℝ] (normalSpace X →L[ℝ] ℝ) :=
  (forgetStrongDual.symm.toLinearMap.comp (weightsLinear X)).toContinuousLinearMap

private theorem weights_apply (X : Points n) (z : Vec m) (v : normalSpace X) :
    weightsCLM X z v = ∑ j, z j * firstVar (expPot (nodes m j)) X v.val := by
  change (∑ j, z j • nodeFirst X j) v = _
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,nodeFirst,
    LinearMap.coe_mk,AddHom.coe_mk]

private theorem shifted_deriv (a w : Fin k → ℝ) (z : Vec m) (t : ℝ) :
    deriv (shiftedKernel a w z) t =
      deriv (finitePot a w) t + ∑ j, z j * deriv (expPot (nodes m j)) t := by
  have hd : HasDerivAt (finitePot a w) (deriv (finitePot a w) t) t := by
    have h : DifferentiableAt ℝ (finitePot a w) t := by unfold finitePot expPot; fun_prop
    exact h.hasDerivAt
  have hsum : HasDerivAt (finitePot (nodes m) z)
      (∑ j, z j * deriv (expPot (nodes m j)) t) t := by
    apply HasDerivAt.fun_sum
    intro j _
    have hc : DifferentiableAt ℝ (expPot (nodes m j)) t := by unfold expPot; fun_prop
    exact hc.hasDerivAt.const_mul (z j)
  exact (hd.add hsum).deriv

theorem shifted_firstVar (a w : Fin k → ℝ) (z : Vec m) (X v : Points n) :
    firstVar (shiftedKernel a w z) X v =
      firstVar (finitePot a w) X v + ∑ l, z l * firstVar (expPot (nodes m l)) X v := by
  unfold firstVar
  simp only [shifted_deriv,add_mul,Finset.sum_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  congr 1
  calc
    _ = ∑ i : Fin n, ∑ l : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        z l * (deriv (expPot (nodes m l)) ⟪X i,X j⟫ * edgeD X v i j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem grad_affine {X : Points n} (hX : UnitPoints X) (a w : Fin k → ℝ) (z : Vec m) :
    normalGrad a w (z,0) = normalGrad a w ((0:Vec m),0) + weightsCLM X z := by
  ext v : 1
  have h0 := normalGrad_zero_eq_var hX a w (0:Vec m) v
  rw [shifted_firstVar] at h0
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] at h0
  rw [normalGrad_zero_eq_var hX,shifted_firstVar,ContinuousLinearMap.add_apply,h0,weights_apply]

private theorem affine_deriv {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : D →L[ℝ] F) (c : F) :
    HasFDerivAt (fun x => c + L x) L 0 := by
  exact L.hasFDerivAt.const_add c

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem gradient_parameter_deriv {X : Points n} (hX : UnitPoints X) (a w : Fin k → ℝ) :
    (fderiv ℝ (normalGrad a w) ((0:Vec m),0)).comp
      (ContinuousLinearMap.inl ℝ (Vec m) (normalSpace X)) = weightsCLM X := by
  have hin : HasFDerivAt (fun z : Vec m => (z,(0 : normalSpace X)))
      (ContinuousLinearMap.inl ℝ (Vec m) (normalSpace X)) 0 :=
    hasFDerivAt_prodMk_left (0 : Vec m) (0 : normalSpace X)
  have hc := ((normalGrad_smooth hX a w).differentiable (by norm_num) ((0:Vec m),0)).hasFDerivAt.comp
    (f:=fun z : Vec m => (z,(0 : normalSpace X))) (0 : Vec m) hin
  have hc' : HasFDerivAt (fun z : Vec m => normalGrad a w (z,0)) (weightsCLM X) 0 := by
    have he : (fun z : Vec m => normalGrad a w (z,0)) =
        (fun z : Vec m => normalGrad a w ((0 : Vec m),0) + weightsCLM X z) :=
      funext (grad_affine hX a w)
    rw [he]
    exact affine_deriv (D:=Vec m) (F:=normalSpace X →L[ℝ] ℝ) (weightsCLM X)
      (normalGrad a w ((0:Vec m),0))
  exact hc.unique hc'

theorem weight_rows {X : Points n} (hX : Configuration X) (hR : FullRank X)
    (h502 : M502) (hm : (InnerValues X).ncard ≤ m) (her : EdgeRank X r) :
    ∃ v : Fin r → normalSpace X, LinearIndependent ℝ (fun i => (weightsLinear X (m:=m)).flip (v i)) := by
  obtain ⟨v,hv⟩ := edge_rank_normal hR her
  refine ⟨v,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  let u : normalSpace X := ∑ j, c j • v j
  have h0 : (weightsLinear X (m:=m)).flip u = 0 := by
    simpa only [u,map_sum,map_smul] using hc
  have hj (j : Fin m) : firstVar (expPot (nodes m j)) X u.val = 0 := by
    classical
    have he := DFunLike.congr_fun h0 (Pi.single j (1 : ℝ))
    change weightsCLM X (Pi.single j 1) u = 0 at he
    rw [weights_apply,Finset.sum_eq_single j] at he
    · simpa [Pi.single_apply] using he
    · intro l _ hl
      simp [Pi.single_apply,hl,Ne.symm hl]
    · intro hn
      exact False.elim (hn (Finset.mem_univ j))
  have hu : groupedD X u.val = 0 :=
    (h502 n m X u.val hX hm).mp hj
  have he : ∑ j, c j • groupedLinear X (v j).val = 0 := by
    have hs : (groupedLinear X).comp (normalSpace X).subtype u = 0 := hu
    simpa only [u,map_sum,map_smul,LinearMap.comp_apply,Submodule.subtype_apply] using hs
  exact (Fintype.linearIndependent_iff.mp hv) c he i

end Sphere.Proofs.M504Work
