import SphereWork.M582.Jets
import SphereWork.M582.Locate

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {d : ℕ} {X : Points 8} {f : ℝ → ℝ} {q : ℝ}

private lemma center_test (rk : FullRank X) {v : Points 8}
    (h : ∀ i, ⟪X i,∑ j, v j⟫ = 0) : Centered v := by
  let S := ∑ j, v j
  have z (p : E) : ⟪p,S⟫ = 0 := by
    have hp : p ∈ Submodule.span ℝ (range X) := by
      rw [show Submodule.span ℝ (range X) = ⊤ from rk]; trivial
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact h i
    | zero => simp
    | add x y _ _ a b => rw [inner_add_left,a,b,add_zero]
    | smul c x _ a => rw [real_inner_smul_left,a,mul_zero]
  exact inner_self_eq_zero.mp (z S)

variable (e : Vec d ≃L[ℝ] sectionSpace X)

lemma kernel (cx : Configuration X) (sx : Centered X) (rk : FullRank X)
    {v : Vec d} (h : ∀ i, localRow e q i 0 = 0 → fderiv ℝ (localRow e q i) 0 v = 0) :
    Centered (e v).val ∧ ∀ a ∈ activeAt X q, edgeD X (e v).val a.1 a.2 = 0 := by
  have h' (a : Row 8) : indexRow e q a 0 = 0 → fderiv ℝ (indexRow e q a) 0 v = 0 := by
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Row 8)).symm.surjective a
    exact h i
  constructor
  · apply center_test rk
    intro i
    rw [← (sum_d e cx sx q i v).1]
    exact h' _ (by simp [indexRow,row,balance,show (∑ j, X j) = 0 from sx])
  · rintro ⟨i,j⟩ ⟨ij,eq⟩
    change i < j at ij
    change ⟪X i,X j⟫ = q at eq
    change edgeD X (e v).val i j = 0
    rw [← edge_d e cx q i j ij]
    exact h' _ (by simp [indexRow,row,ij,eq])

set_option maxHeartbeats 600000 in
lemma preparation (cap : Capped f q X) (rk : FullRank X) (tx : HasType X D2d [4,4])
    (hf : ContDiff ℝ 3 f) (hp : centeredPositive X q f) :
    ∃ u, penaltyOK (base e f) (localRow e q) 1 u := by
  obtain ⟨cx,sx,mx⟩ := cap.feasible
  obtain ⟨y,ty,sy,first,second⟩ := hp
  obtain ⟨u,su,de⟩ := normal_lift e sx ty sy
  have diff := lag_derivatives e cx sx hf su de q
  have stat := unrestricted_first (f := f) (q := q) cx tx ty sy first
  refine ⟨u,zero_lt_one,((base_reg e cx hf).of_le (by decide)).contDiffAt,?_,?_,?_⟩
  · intro i
    have h : ContDiff ℝ 3 (localRow e q i) := index_reg e cx q _
    refine ⟨(h.of_le (by decide)).contDiffAt,?_⟩
    change rows q i (chart e 0) ≤ 0
    rw [chart_zero]
    exact (feasible_iff X).mpr ⟨mx,sx⟩ i
  · change fderiv ℝ (lag e q u f) 0 = 0
    apply ContinuousLinearMap.ext
    intro v
    have nv : normalSlice X (e v).val := (e v).property
    exact (diff v).1.trans (stat _ nv.1)
  · intro v ne ker
    obtain ⟨cv,kv⟩ := kernel e cx sx rk ker
    have nv : normalSlice X (e v).val := (e v).property
    have nr : ¬ Rotational X (e v).val := by
      intro r
      apply ne
      apply e.injective
      rw [map_zero]
      exact Subtype.ext (eq_zero_of_normal_rotational nv r)
    change 0 < hessAt (lag e q u f) 0 v
    rw [(diff v).2]
    exact second _ nv.1 cv nr kv

/-- Local uniqueness with positive Hessian in normal coordinates. -/
lemma local_result (h512 : M512) (cap : Capped f q X) (rk : FullRank X)
    (tx : HasType X D2d [4,4]) (hf : ContDiff ℝ 3 f) (hp : centeredPositive X q f) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ H in atTop,
      let F := aug f q H ∘ chart e
      ∃ x, ‖x‖ < r ∧ minimizesBall F r x ∧ (∀ z, minimizesBall F r z → z = x) ∧
        ∀ v, v ≠ 0 → 0 < hessAt F x v := by
  obtain ⟨u,hu⟩ := preparation e cap rk tx hf hp
  exact h512 _ _ _ _ _ _ hu

end Sphere.Proofs.M582Work
