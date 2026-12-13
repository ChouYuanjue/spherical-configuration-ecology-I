import SphereTasks.Part1B
import SphereTasks.Part5

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M515Work

private lemma prod_chain (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (u' : ℝ)
    (hFdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (0, u 0))
    (hu : HasDerivAt u u' 0) :
    HasDerivAt (fun t => f t (u t))
      (deriv (fun t => f t (u 0)) 0 + deriv (f 0) (u 0) * u') 0 := by
  let F : ℝ × ℝ → ℝ := fun p => f p.1 p.2
  let γ : ℝ → ℝ × ℝ := fun t => (t, u t)
  let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ F (0, u 0)
  have hF : HasFDerivAt F L (0, u 0) := hFdiff.hasFDerivAt
  have hpair : HasDerivAt γ (1, u') 0 := (hasDerivAt_id (0 : ℝ)).prodMk hu
  have hcomp := hF.comp_hasDerivAt (f := γ) 0 hpair
  have hL1 : L (1, 0) = deriv (fun t => f t (u 0)) 0 := by
    have hp1 : HasDerivAt (fun t : ℝ => (t, u 0)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (u 0))
    exact (hF.comp_hasDerivAt (f := fun t => (t, u 0)) 0 hp1).deriv.symm
  have hL2 : L ((0 : ℝ), (1 : ℝ)) = deriv (f 0) (u 0) := by
    have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ), y)) ((0 : ℝ), (1 : ℝ)) (u 0) :=
      (hasDerivAt_const (u 0) (0 : ℝ)).prodMk (hasDerivAt_id (u 0))
    exact (hF.comp_hasDerivAt (f := fun y : ℝ => ((0 : ℝ), y)) (u 0) hp2).deriv.symm
  have hL_split : L (1, u') = deriv (fun t => f t (u 0)) 0 + deriv (f 0) (u 0) * u' := by
    have hvec : ((1 : ℝ), u') = ((1 : ℝ), (0 : ℝ)) + u' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    calc L (1, u') = L (1, 0) + u' * L (0, 1) := by rw [hvec, L.map_add, L.map_smul, smul_eq_mul]
      _ = deriv (fun t => f t (u 0)) 0 + deriv (f 0) (u 0) * u' := by rw [hL1, hL2, mul_comm]
  exact hcomp.congr_deriv hL_split

private lemma hasDerivAt_inner_pair {a b : ℝ → E} {a' b' : E}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) :
    HasDerivAt (fun t => inner ℝ (a t) (b t)) (inner ℝ a' (b 0) + inner ℝ (a 0) b') 0 := by
  have hcoord : ∀ k : Fin 3, HasDerivAt (fun t => a t k) (a' k) 0 := by
    intro k
    let p : E →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun x : E => x k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by change ‖x k‖ ≤ 1 * ‖x‖; rw [one_mul]; exact PiLp.norm_apply_le x k)
    exact p.hasFDerivAt.comp_hasDerivAt 0 ha
  have hcoord_b : ∀ k : Fin 3, HasDerivAt (fun t => b t k) (b' k) 0 := by
    intro k
    let p : E →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun x : E => x k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by change ‖x k‖ ≤ 1 * ‖x‖; rw [one_mul]; exact PiLp.norm_apply_le x k)
    exact p.hasFDerivAt.comp_hasDerivAt 0 hb
  have hmul : ∀ k : Fin 3, HasDerivAt (fun t => b t k * a t k) (b' k * a 0 k + b 0 k * a' k) 0 :=
    fun k => (hcoord_b k).fun_mul (hcoord k)
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ => hmul k
  have heq : (fun t => inner ℝ (a t) (b t)) = fun t => ∑ k : Fin 3, b t k * a t k := by
    funext t
    rw [PiLp.inner_apply]
    rfl
  rw [heq]
  refine hsum.congr_deriv ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_add_distrib]
  ring

end M515Work
open M515Work

theorem verifiedM515 (_hM125 : M125) : M515 := by
  intro n f X hX hcfg hstat hfd
  have hXi : ∀ i : Fin n, DifferentiableAt ℝ (fun t => X t i) 0 :=
    fun i => (differentiableAt_pi.mp hX) i
  let v : Points n := fun i => deriv (fun t => X t i) 0
  have hv : ∀ i : Fin n, HasDerivAt (fun t => X t i) (v i) 0 :=
    fun i => (hXi i).hasDerivAt
  have hv_tan : Tangent (X 0) v := by
    intro i
    have hself := hasDerivAt_inner_pair (hv i) (hv i)
    have hconst_ev : (fun t => inner ℝ (X t i) (X t i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
      refine hcfg.mono fun t ht => ?_
      dsimp only
      rw [real_inner_self_eq_norm_sq, ht.2 i, one_pow]
    have hzero : HasDerivAt (fun t => inner ℝ (X t i) (X t i)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst_ev
    have heq := hself.unique hzero
    have hcomm : inner ℝ (v i) (X 0 i) = inner ℝ (X 0 i) (v i) := real_inner_comm _ _
    rw [hcomm] at heq
    linarith
  have hterm : ∀ i j : Fin n, i < j →
      HasDerivAt (fun t => f t (inner ℝ (X t i) (X t j)))
        (deriv (fun t => f t (inner ℝ (X 0 i) (X 0 j))) 0 +
          deriv (f 0) (inner ℝ (X 0 i) (X 0 j)) * edgeD (X 0) v i j) 0 := by
    intro i j hij
    exact prod_chain f (fun t => inner ℝ (X t i) (X t j)) (edgeD (X 0) v i j)
      (hfd _ ⟨i, j, hij, rfl⟩) (hasDerivAt_inner_pair (hv i) (hv j))
  have hsum_deriv : HasDerivAt (fun t => Energy (dot (f t)) (X t))
      (∑ i : Fin n, ∑ j ∈ Finset.univ with i < j,
        (deriv (fun t => f t (inner ℝ (X 0 i) (X 0 j))) 0 +
          deriv (f 0) (inner ℝ (X 0 i) (X 0 j)) * edgeD (X 0) v i j)) 0 := by
    simpa [Energy, dot] using HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j hj => hterm i j (Finset.mem_filter.mp hj).2
  have hsum_eq : (∑ i : Fin n, ∑ j ∈ Finset.univ with i < j,
      (deriv (fun t => f t (inner ℝ (X 0 i) (X 0 j))) 0 +
        deriv (f 0) (inner ℝ (X 0 i) (X 0 j)) * edgeD (X 0) v i j)) =
      Energy (dot (fun u => deriv (fun t => f t u) 0)) (X 0) := by
    simp only [Finset.sum_add_distrib]
    have hstat0 : (∑ i : Fin n, ∑ j ∈ Finset.univ with i < j,
        deriv (f 0) (inner ℝ (X 0 i) (X 0 j)) * edgeD (X 0) v i j) = 0 :=
      hstat v hv_tan
    rw [hstat0, add_zero]
    rfl
  exact hsum_deriv.congr_deriv hsum_eq

end Sphere.Proofs
