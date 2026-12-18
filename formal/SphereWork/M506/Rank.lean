import SphereWork.M506.Slice

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n m r : ℕ} {X : Points n}

/-- One common family suffices even after all edge groups split. -/
lemma value_bound (X : Points n) : (InnerValues X).ncard ≤ n * n := by
  let g : Fin n × Fin n → ℝ := fun p => ⟪X p.1, X p.2⟫
  have h : InnerValues X ⊆ Set.range g := by
    rintro _ ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  have a := Set.ncard_le_ncard h (Set.finite_range g)
  rw [← Set.image_univ] at a
  refine a.trans ((Set.ncard_image_le (f:=g) Set.finite_univ).trans ?_)
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]

private def groups (X : Points n) : Points n →ₗ[ℝ] (ℝ → ℝ) where
  toFun := groupedD X
  map_add' := by
    intro u v
    ext t
    unfold groupedD
    simp only [Pi.add_apply,edgeD,inner_add_left,inner_add_right]
    simp only [add_add_add_comm (⟪u _, X _⟫) (⟪v _, X _⟫), Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    ext t
    simp [groupedD,edgeD,real_inner_smul_left,real_inner_smul_right,← mul_add,Finset.mul_sum]

def probes (m : ℕ) (X : Points n) : Points n →ₗ[ℝ] Vec m where
  toFun v := fun j => firstVar (expPot (j.val+1 : ℝ)) X v
  map_add' := by
    intro u v
    ext k
    simp only [Pi.add_apply,firstVar,edgeD,inner_add_left,inner_add_right]
    simp only [add_add_add_comm (⟪u _, X _⟫) (⟪v _, X _⟫), mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    ext k
    simp only [Pi.smul_apply,firstVar,edgeD,real_inner_smul_left,real_inner_smul_right,
      RingHom.id_apply,smul_eq_mul,← mul_add,Finset.mul_sum,mul_left_comm a]

lemma independent_iff (h502 : M502) (hc : Configuration X) (hm : n*n ≤ m)
    (v : Fin r → Points n) :
    LinearIndependent ℝ (fun i => probes m X (v i)) ↔
      LinearIndependent ℝ (fun i => groupedD X (v i)) := by
  have e (w) : probes m X w = 0 ↔ groups X w = 0 := by
    rw [funext_iff]
    exact h502 n m X w hc ((value_bound X).trans hm)
  change _ ↔ LinearIndependent ℝ (fun i => groups X (v i))
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  exact forall_congr' fun a => imp_congr_left (by simp only [← map_smul, ← map_sum, e])

/-- Testing by exponentials avoids choosing a continuous numbering of inner values. -/
theorem rank_near (h502 : M502) (hc : Configuration X) (hr : EdgeRank X r) :
    ∀ᶠ Y in 𝓝 X, Configuration Y → EdgeRank Y r := by
  obtain ⟨v,ht,hi⟩ := hr
  let u (Y : Points n) (k : Fin r) (i : Fin n) := v k i - ⟪Y i,v k i⟫ • Y i
  let P (Y : Points n) (i : Fin r) := probes (n*n) Y (u Y i)
  have hP : Continuous P := by
    have dc (s : ℝ) : Continuous (deriv (expPot s)) :=
      (show ContDiff ℝ 1 (expPot s) by unfold expPot; fun_prop).continuous_deriv le_rfl
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun Y => firstVar (expPot (j.val+1 : ℝ)) Y (u Y i))
    unfold firstVar edgeD u
    fun_prop (disch := exact dc _)
  have he : u X = v := by funext i j; simp [u,ht i j]
  have h0 : LinearIndependent ℝ (P X) := by
    unfold P
    rw [he]
    exact (independent_iff h502 hc le_rfl v).mpr hi
  filter_upwards [(hP.tendsto X).eventually h0.eventually] with Y hY c
  refine ⟨u Y,?_,(independent_iff h502 c le_rfl (u Y)).mp hY⟩
  intro i j
  simp [u,inner_sub_right,real_inner_smul_right,c.2]

/-- Project away rotations while retaining all probe values. -/
lemma normal_probes (h502 : M502) (hc : Configuration X) (hm : n*n ≤ m) (hr : EdgeRank X r) :
    ∃ v : Fin r → sectionSpace X, LinearIndependent ℝ (fun i => probes m X (v i).val) := by
  obtain ⟨v,ht,hi⟩ := hr
  have proj (i) : ∃ u : sectionSpace X, probes m X u.val = probes m X (v i) := by
    obtain ⟨A,hA⟩ := project X (v i)
    let y : Points n := fun j => A.val (X j)
    have hn : normalSlice X (v i - y) := by
      constructor
      · intro j
        have hz := A.property (X j) (X j)
        rw [real_inner_comm (X j)] at hz
        rw [Pi.sub_apply,inner_sub_right,ht]
        unfold y
        linarith
      · rintro z ⟨B,hB,e⟩
        simp only [e]
        exact hA ⟨B.toContinuousLinearMap,hB⟩
    have zero : probes m X y = 0 := by
      funext j
      change firstVar _ X y = 0
      have he (i j) : edgeD X y i j = 0 := A.property (X i) (X j)
      simp [firstVar,he]
    refine ⟨⟨_,hn⟩,?_⟩
    change probes m X (v i - y) = _
    rw [map_sub,zero,sub_zero]
  choose u hu using proj
  refine ⟨u,?_⟩
  simp_rw [hu]
  exact (independent_iff h502 hc hm v).mpr hi

end Sphere.Proofs.M506Work
