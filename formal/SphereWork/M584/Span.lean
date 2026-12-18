/- Openness of spanning, adapted from SphereProofs/M501.lean by
   @ChouYuanjue (PR #726), a8eef9eac248fe45f3af9cf2fa5c7dce3fd9ee60,
   CC BY-NC 4.0. -/
import SphereWork.M584.Shape

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X : Points n}

private lemma rank_open (rk : FullRank X) : ∀ᶠ Y in 𝓝 X, FullRank Y := by
  let φ : Points n →ₗ[ℝ] E →L[ℝ] Vec n :=
    { toFun := fun Y => LinearMap.toContinuousLinearMap
        { toFun := fun v i => ⟪Y i,v⟫
          map_add' := by intro v w;funext i;exact inner_add_right _ _ _
          map_smul' := by intro c v;funext i;exact real_inner_smul_right _ _ _ }
      map_add' := by
        intro Y Z
        ext v i
        exact inner_add_left (Y i) (Z i) v
      map_smul' := by
        intro c Y
        ext v i
        exact real_inner_smul_left (Y i) v c }
  have inj : Function.Injective (φ X) := by
    intro x y eq
    have h : ∀ z : E, ⟪z,x-y⟫ = 0 := by
      intro z
      have hx : z ∈ Submodule.span ℝ (Set.range X) := by rw [rk];exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i,rfl⟩ := ha
        rw [inner_sub_right]
        exact sub_eq_zero.mpr (congrFun eq i)
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
      | smul c a _ ha => rw [real_inner_smul_left,ha,mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (h _))
  have ev : ∀ᶠ Y in 𝓝 X, Function.Injective (φ Y) :=
    φ.continuous_of_finiteDimensional.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem inj)
  filter_upwards [ev] with Y h
  unfold FullRank
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  change x = 0
  apply h
  rw [map_zero]
  exact funext fun i => hx _ (Submodule.subset_span ⟨i,rfl⟩)


lemma rank_radius (rk : FullRank X) :
    ∃ r > 0, ∀ Y : Points n, dist (shape Y) (shape X) < r → FullRank Y := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (rank_open rk)
  refine ⟨r,hr,fun Y hy => ?_⟩
  rw [dist_comm] at hy
  obtain ⟨Q,σ,e⟩ := (shape_dist_le_iff X Y dist_nonneg).mp (le_refl _)
  let Z := fun i => Q (Y (σ i))
  have hz : FullRank Z := by
    apply h
    rw [dist_comm]
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr ?_) hy
    intro i
    rw [dist_eq_norm]; exact e i
  unfold FullRank
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  have eq : Q x ∈ (Submodule.span ℝ (range Z))ᗮ := by
    intro z hmem
    induction hmem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      change ⟪Q (Y (σ i)),Q x⟫ = 0
      rw [Q.inner_map_map]
      exact hx _ (Submodule.subset_span ⟨σ i,rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
    | smul c a _ ha => rw [real_inner_smul_left,ha,mul_zero]
  change x = 0
  apply Q.injective
  rw [map_zero]
  exact inner_self_eq_zero.mp (eq _ (by rw [show Submodule.span ℝ (range Z) = ⊤ from hz]; trivial))

private lemma quad_zero {a r : ℝ} (ap : 0 < a) (rp : 0 < r) (x : E)
    (h₁ : ⟪xyz r r a,x⟫ = 0) (h₂ : ⟪xyz (-r) (-r) a,x⟫ = 0)
    (h₃ : ⟪xyz r (-r) (-a),x⟫ = 0) : x = 0 := by
  have ip (s t u : ℝ) : ⟪xyz s t u,x⟫ = x 0*s + x 1*t + x 2*u := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp only [RCLike.inner_apply,conj_trivial]
    rfl
  rw [ip] at h₁ h₂ h₃
  have h0 : x 0 = 0 := (mul_eq_zero.mp (show x 0 * r = 0 by linarith)).resolve_right rp.ne'
  have h1 : x 1 = 0 := (mul_eq_zero.mp (show x 1 * r = 0 by linarith)).resolve_right rp.ne'
  have h2 : x 2 = 0 := (mul_eq_zero.mp (show x 2 * a = 0 by linarith)).resolve_right ap.ne'
  ext i; fin_cases i <;> simp [h0,h1,h2]

lemma z_spans {Z : Points 8} {q : ℝ} (h : AsZ Z q) : FullRank Z := by
  obtain ⟨Q,a,b,ba,bp,_,sq,e⟩ := h
  let r := Real.sqrt ((1-a^2)/2)
  have ap : 0 < a := bp.trans_le ba
  have rp : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos bp,sq_nonneg q])
  unfold FullRank
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  have vanish (p : E) (hp : p ∈ signedGroup ![(1-a^2)/2,(1-a^2)/2,a^2] 1) :
      ⟪p,Q x⟫ = 0 := by
    have he : p ∈ range (fun i => Q (Z i)) := by rw [e]; exact Or.inl hp
    obtain ⟨i,rfl⟩ := he
    rw [Q.inner_map_map]
    exact hx _ (Submodule.subset_span ⟨i,rfl⟩)
  change x = 0
  apply Q.injective
  rw [map_zero]
  apply quad_zero ap rp
  · apply vanish
    refine ⟨![1,1,1],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [Sign]
    · norm_num [Fin.prod_univ_three]
    · intro i; fin_cases i <;> simp [xyz,r,Real.sqrt_sq ap.le]
  · apply vanish
    refine ⟨![-1,-1,1],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [Sign]
    · norm_num [Fin.prod_univ_three]
    · intro i; fin_cases i <;> simp [xyz,r,Real.sqrt_sq ap.le]
  · apply vanish
    refine ⟨![1,-1,-1],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [Sign]
    · norm_num [Fin.prod_univ_three]
    · intro i; fin_cases i <;> simp [xyz,r,Real.sqrt_sq ap.le]

end Sphere.Proofs.M584Work
