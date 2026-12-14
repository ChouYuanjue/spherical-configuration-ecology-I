import SphereTasks.Part1B
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

open scoped BigOperators Topology RealInnerProductSpace
open Sphere Sphere.Tasks
namespace Sphere.Proofs

private lemma feasible_rank_bound {n d : ℕ} (K : Submodule ℝ (Vec n)) (G : GramMat n)
    (hdn : d < n) (hK : Module.finrank ℝ K = n-d-1) (hG : galeFeasible K G) :
    G.rank ≤ d + 1 := by
  have hker : K ≤ G.mulVecLin.ker := by
    intro x hx
    change G.mulVec x = 0
    exact hG.2.2 x hx
  have hdim : Module.finrank ℝ K ≤ Module.finrank ℝ G.mulVecLin.ker := Submodule.finrank_mono hker
  have hr := G.mulVecLin.finrank_range_add_finrank_ker
  have hr' : G.rank + Module.finrank ℝ G.mulVecLin.ker = n := by
    simpa [Matrix.rank, Module.finrank_pi] using hr
  omega

private lemma feasible_entry_bound {n : ℕ} (K : Submodule ℝ (Vec n)) (G : GramMat n)
    (hG : galeFeasible K G) (i j : Fin n) : |G i j| ≤ 1 := by
  let e : Fin 2 → Fin n := ![i,j]
  have hsub := (hG.1.submatrix e).det_nonneg
  have hsym : G j i = G i j := by
    have hh := hG.1.isHermitian.apply i j
    simpa using hh
  rw [Matrix.det_fin_two] at hsub
  simp only [Matrix.submatrix_apply] at hsub
  have hsq : (G i j)^2 ≤ 1 := by
    simpa [e, hG.2.1, hsym, pow_two] using hsub
  exact (sq_le_one_iff_abs_le_one _).mp hsq

private lemma feasible_compact {n : ℕ} (K : Submodule ℝ (Vec n)) :
    IsCompact {G : GramMat n | galeFeasible K G} := by
  classical
  have hclosed : IsClosed {G : GramMat n | galeFeasible K G} := by
    have heq : {G : GramMat n | galeFeasible K G} =
      {G : GramMat n | G.PosSemidef} ∩
      (⋂ i : Fin n, {G : GramMat n | G i i = 1}) ∩
      (⋂ x : Vec n, ⋂ (_ : x ∈ K), {G : GramMat n | G.mulVec x = 0}) := by
      ext G
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, galeFeasible]
      tauto
    rw [heq]
    apply IsClosed.inter (IsClosed.inter Matrix.posSemidef_is_closed ?_) ?_
    · exact isClosed_iInter fun i => isClosed_eq ((continuous_apply i).comp (continuous_apply i)) continuous_const
    · apply isClosed_iInter
      intro x
      apply isClosed_iInter
      intro hx
      apply isClosed_eq _ continuous_const
      apply continuous_pi
      intro i
      change Continuous (fun G : GramMat n => ∑ j, G i j * x j)
      fun_prop
  have hbox : IsCompact {G : GramMat n | ∀ i j, G i j ∈ Set.Icc (-1:ℝ) 1} := by
    change IsCompact {G : Fin n → Fin n → ℝ | ∀ i, G i ∈ {r : Fin n → ℝ | ∀ j, r j ∈ Set.Icc (-1:ℝ) 1}}
    apply isCompact_pi_infinite
    intro i
    apply isCompact_pi_infinite
    intro j
    exact isCompact_Icc
  apply hbox.of_isClosed_subset hclosed
  intro G hG i j
  exact abs_le.mp (feasible_entry_bound K G hG i j)

private lemma cost_strict_midpoint {n : ℕ} (K : Submodule ℝ (Vec n))
    (G H : GramMat n) (B : Set ℝ) (f : ℝ → ℝ)
    (hG : galeFeasible K G) (hH : galeFeasible K H)
    (hGB : beforeContact G B) (hHB : beforeContact H B)
    (hconv : StrictConvexOn ℝ B f) (hne : G ≠ H) :
    galeCost f ((1/2:ℝ) • G + (1/2:ℝ) • H) <
      (1/2:ℝ) * galeCost f G + (1/2:ℝ) * galeCost f H := by
  classical
  have hsymG (i j : Fin n) : G i j = G j i := by
    have hh := hG.1.isHermitian.apply i j
    simpa using hh.symm
  have hsymH (i j : Fin n) : H i j = H j i := by
    have hh := hH.1.isHermitian.apply i j
    simpa using hh.symm
  have hdiff : ∃ i j : Fin n, i < j ∧ G i j ≠ H i j := by
    by_contra hn
    push_neg at hn
    apply hne
    ext i j
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hn i j hij
    · subst j
      rw [hG.2.1, hH.2.1]
    · rw [hsymG i j, hsymH i j]
      exact hn j i hij
  obtain ⟨i₀,j₀,hij,hijne⟩ := hdiff
  have hle (i j : Fin n) (hij : i < j) :
      f ((1/2:ℝ) * G i j + (1/2:ℝ) * H i j) ≤ (1/2:ℝ)*f (G i j) + (1/2:ℝ)*f (H i j) := by
    have hh : f ((1/2:ℝ) • G i j + (1/2:ℝ) • H i j) ≤ (1/2:ℝ) • f (G i j) + (1/2:ℝ) • f (H i j) :=
      hconv.convexOn.2 (hGB i j hij) (hHB i j hij) (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_eq_mul] using hh
  have hlt : f ((1/2:ℝ) * G i₀ j₀ + (1/2:ℝ) * H i₀ j₀) < (1/2:ℝ)*f (G i₀ j₀) + (1/2:ℝ)*f (H i₀ j₀) := by
    have hh : f ((1/2:ℝ) • G i₀ j₀ + (1/2:ℝ) • H i₀ j₀) < (1/2:ℝ) • f (G i₀ j₀) + (1/2:ℝ) • f (H i₀ j₀) :=
      hconv.2 (hGB i₀ j₀ hij) (hHB i₀ j₀ hij) hijne (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_eq_mul] using hh
  unfold galeCost
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i hi
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    exact hle i j (Finset.mem_filter.mp hj).2
  · refine ⟨i₀, Finset.mem_univ _, ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro j hj
      exact hle i₀ j (Finset.mem_filter.mp hj).2
    · exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hlt⟩

private lemma feasible_midpoint {n : ℕ} (K : Submodule ℝ (Vec n)) (G H : GramMat n)
    (hG : galeFeasible K G) (hH : galeFeasible K H) :
    galeFeasible K ((1/2:ℝ) • G + (1/2:ℝ) • H) := by
  refine ⟨(hG.1.smul (by norm_num : (0:ℝ) ≤ 1/2)).add (hH.1.smul (by norm_num : (0:ℝ) ≤ 1/2)), ?_, ?_⟩
  · intro i
    simp [hG.2.1 i, hH.2.1 i]
    norm_num
  · intro x hx
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, hG.2.2 x hx, hH.2.2 x hx]

private lemma midpoint_beforeContact {n : ℕ} (G H : GramMat n) (B : Set ℝ)
    (hconv : Convex ℝ B) (hG : beforeContact G B) (hH : beforeContact H B) :
    beforeContact ((1/2:ℝ) • G + (1/2:ℝ) • H) B := by
  intro i j hij
  have hh := hconv (hG i j hij) (hH i j hij) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hh

private lemma minimizer_unique {n : ℕ} (K : Submodule ℝ (Vec n)) (B : Set ℝ) (f : ℝ → ℝ)
    (hconv : StrictConvexOn ℝ B f) (G : GramMat n) (hG : galeFeasible K G)
    (hGB : beforeContact G B)
    (hmin : ∀ H, galeFeasible K H → beforeContact H B → galeCost f G ≤ galeCost f H) :
    ∀ H, galeFeasible K H → beforeContact H B → H ≠ G → galeCost f G < galeCost f H := by
  intro H hH hHB hne
  have hm := hmin ((1/2:ℝ) • G + (1/2:ℝ) • H) (feasible_midpoint K G H hG hH)
    (midpoint_beforeContact G H B hconv.1 hGB hHB)
  have hs := cost_strict_midpoint K G H B f hG hH hGB hHB hconv (Ne.symm hne)
  linarith

private lemma rank_two_has_strict_edge {n : ℕ} (K : Submodule ℝ (Vec n))
    (G : GramMat n) (hG : galeFeasible K G) (hrank : 2 ≤ G.rank) :
    ∃ i j : Fin n, i < j ∧ G i j < 1 := by
  classical
  by_contra hn
  push_neg at hn
  have hone : ∀ i j : Fin n, G i j = 1 := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · have hh := (abs_le.mp (feasible_entry_bound K G hG i j)).2
      linarith [hn i j hij]
    · subst j
      exact hG.2.1 i
    · have hsym : G i j = G j i := by
        have hh := hG.1.isHermitian.apply i j
        simpa using hh.symm
      rw [hsym]
      have hh := (abs_le.mp (feasible_entry_bound K G hG j i)).2
      linarith [hn j i hij]
  have heq : G = Matrix.vecMulVec (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) := by
    ext i j
    change G i j = (1:ℝ) * 1
    simp [hone]
  have hh := Matrix.rank_vecMulVec_le (fun _ : Fin n => (1:ℝ)) (fun _ : Fin n => (1:ℝ))
  rw [← heq] at hh
  omega

private lemma cost_continuous_on {n : ℕ} (K : Submodule ℝ (Vec n))
    (B : Set ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f B)
    (T : Set (GramMat n)) (hT : ∀ G ∈ T, beforeContact G B) :
    ContinuousOn (galeCost f) T := by
  classical
  unfold galeCost
  apply continuousOn_finsetSum
  intro i hi
  apply continuousOn_finsetSum
  intro j hj
  have heval : Continuous (fun G : GramMat n => G i j) := (continuous_apply j).comp (continuous_apply i)
  exact hf.comp heval.continuousOn (fun G hG => hT G hG i j (Finset.mem_filter.mp hj).2)

private lemma exists_minimizer_closed {n : ℕ} (K : Submodule ℝ (Vec n))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hne : ∃ G, galeFeasible K G) :
    ∃ G, galeFeasible K G ∧ ∀ H, galeFeasible K H → galeCost f G ≤ galeCost f H := by
  let T : Set (GramMat n) := {G | galeFeasible K G}
  have hT : ∀ G ∈ T, beforeContact G (Set.Icc (-1) 1) := by
    intro G hG i j hij
    exact abs_le.mp (feasible_entry_bound K G hG i j)
  have hc := cost_continuous_on K (Set.Icc (-1) 1) f hf T hT
  obtain ⟨G,hG,hmin⟩ := (feasible_compact K).exists_isMinOn hne hc
  exact ⟨G,hG,hmin⟩

private lemma feasible_kernel_eq {n d : ℕ} (K : Submodule ℝ (Vec n)) (G : GramMat n)
    (hdn : d < n) (hK : Module.finrank ℝ K = n-d-1) (hG : galeFeasible K G)
    (hrank : G.rank = d + 1) : K = G.mulVecLin.ker := by
  have hker : K ≤ G.mulVecLin.ker := by
    intro x hx
    change G.mulVec x = 0
    exact hG.2.2 x hx
  have hr := G.mulVecLin.finrank_range_add_finrank_ker
  have hr' : G.rank + Module.finrank ℝ G.mulVecLin.ker = n := by
    simpa [Matrix.rank, Module.finrank_pi] using hr
  have hd : Module.finrank ℝ K = Module.finrank ℝ G.mulVecLin.ker := by omega
  exact Submodule.eq_of_le_of_finrank_eq hker hd

private lemma edge_cost_upper {n : ℕ} (G H : GramMat n) (B : Set ℝ) (f : ℝ → ℝ)
    (hmono : StrictMonoOn f B) (hleft : (-1:ℝ) ∈ B) (hG : beforeContact G B)
    (hlower : ∀ i j, i < j → (-1:ℝ) ≤ G i j) (hcost : galeCost f G ≤ galeCost f H)
    (i j : Fin n) (hij : i < j) :
    f (G i j) ≤ galeCost f H - (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l => k < l), f (-1)) + f (-1) := by
  classical
  have hnon (k l : Fin n) (hkl : k < l) : 0 ≤ f (G k l) - f (-1) := by
    exact sub_nonneg.mpr (hmono.monotoneOn hleft (hG k l hkl) (hlower k l hkl))
  let E : Fin n → ℝ := fun k => ∑ l ∈ Finset.univ.filter (fun l => k < l), (f (G k l) - f (-1))
  have he : ∀ k, 0 ≤ E k := by
    intro k
    apply Finset.sum_nonneg
    intro l hl
    exact hnon k l (Finset.mem_filter.mp hl).2
  have h1 : f (G i j) - f (-1) ≤ E i :=
    Finset.single_le_sum (fun l hl => hnon i l (Finset.mem_filter.mp hl).2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  have h2 : E i ≤ ∑ k, E k := Finset.single_le_sum (fun k _ => he k) (Finset.mem_univ i)
  have hs : (∑ k, E k) = galeCost f G - ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l => k < l), f (-1) := by
    simp only [E, Finset.sum_sub_distrib, galeCost]
  linarith

private lemma singular_cutoff (f : ℝ → ℝ) (C : ℝ)
    (hlim : Filter.Tendsto f (𝓝[<] (1:ℝ)) Filter.atTop) :
    ∃ r < 1, ∀ x ∈ Set.Ico (-1:ℝ) 1, f x ≤ C → x ≤ r := by
  have he := eventually_nhdsWithin_iff.mp (hlim.eventually_gt_atTop C)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨1-ε/2, by linarith, ?_⟩
  intro x hx hfx
  by_contra hn
  have hxlt : x < 1 := hx.2
  have hxr : 1 - ε/2 < x := lt_of_not_ge hn
  have hdist : dist x 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith : x-1 < 0)]
    linarith
  have hh := hnear hdist (show x ∈ Set.Iio (1:ℝ) from hx.2)
  linarith

private lemma exists_minimizer_singular {n : ℕ} (K : Submodule ℝ (Vec n))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ico (-1) 1))
    (hm : StrictMonoOn f (Set.Ico (-1) 1))
    (hlim : Filter.Tendsto f (𝓝[<] (1:ℝ)) Filter.atTop)
    (H : GramMat n) (hH : galeFeasible K H) (hHB : beforeContact H (Set.Ico (-1) 1)) :
    ∃ G, galeFeasible K G ∧ beforeContact G (Set.Ico (-1) 1) ∧
      ∀ W, galeFeasible K W → beforeContact W (Set.Ico (-1) 1) → galeCost f G ≤ galeCost f W := by
  classical
  let C : ℝ := galeCost f H - (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l => k < l), f (-1)) + f (-1)
  obtain ⟨r, hr, hcut⟩ := singular_cutoff f C hlim
  let T : Set (GramMat n) := {G | galeFeasible K G ∧ ∀ i j, i < j → G i j ≤ r}
  have hbelongs (G : GramMat n) (hG : galeFeasible K G)
      (hGB : beforeContact G (Set.Ico (-1) 1)) (hcost : galeCost f G ≤ galeCost f H) : G ∈ T := by
    refine ⟨hG, ?_⟩
    intro i j hij
    apply hcut (G i j) (hGB i j hij)
    apply edge_cost_upper G H (Set.Ico (-1) 1) f hm (by norm_num) hGB ?_ hcost i j hij
    intro k l hkl
    exact (abs_le.mp (feasible_entry_bound K G hG k l)).1
  have hTclosed : IsClosed T := by
    have heq : T = {G | galeFeasible K G} ∩ ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {G | G i j ≤ r} := by
      ext G
      simp [T]
    rw [heq]
    apply IsClosed.inter (feasible_compact K).isClosed
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have hcompact : IsCompact T := (feasible_compact K).of_isClosed_subset hTclosed (fun _ hG => hG.1)
  have hTbefore : ∀ G ∈ T, beforeContact G (Set.Ico (-1) 1) := by
    intro G hG i j hij
    exact ⟨(abs_le.mp (feasible_entry_bound K G hG.1 i j)).1, lt_of_le_of_lt (hG.2 i j hij) hr⟩
  have hTnonempty : T.Nonempty := ⟨H, hbelongs H hH hHB le_rfl⟩
  have hcont := cost_continuous_on K (Set.Ico (-1) 1) f hf T hTbefore
  obtain ⟨G,hGT,hmin⟩ := hcompact.exists_isMinOn hTnonempty hcont
  refine ⟨G,hGT.1,hTbefore G hGT, ?_⟩
  intro W hW hWB
  by_cases hw : galeCost f W ≤ galeCost f H
  · exact hmin (hbelongs W hW hWB hw)
  · have hh := hmin (hbelongs H hH hHB le_rfl)
    change galeCost f G ≤ galeCost f H at hh
    exact le_trans hh (le_of_lt (lt_of_not_ge hw))

private lemma ones_in_range {n d : ℕ} (K : Submodule ℝ (Vec n)) (G : GramMat n)
    (hdn : d < n) (hKdim : Module.finrank ℝ K = n-d-1)
    (hKsum : ∀ x ∈ K, ∑ i, x i = 0) (hG : galeFeasible K G)
    (hrank : G.rank = d+1) : ∃ y : Vec n, G.mulVec y = 1 := by
  classical
  let T := Matrix.toEuclideanLin G
  have hsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG.1.isHermitian
  let one : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (1 : Vec n)
  have hk : one ∈ T.kerᗮ := by
    apply (Submodule.mem_orthogonal T.ker one).mpr
    intro x hx
    have hx' : G.mulVec x.ofLp = 0 := by
      have hh : T x = 0 := hx
      change WithLp.toLp 2 (G.mulVec x.ofLp) = 0 at hh
      exact WithLp.toLp_injective 2 hh
    have hm : x.ofLp ∈ K := by
      rw [feasible_kernel_eq K G hdn hKdim hG hrank]
      change G.mulVec x.ofLp = 0
      exact hx'
    have hs := hKsum x.ofLp hm
    change (⟪x, one⟫ : ℝ) = 0
    rw [PiLp.inner_apply]
    simpa [one, RCLike.inner_apply, starRingEnd_apply, star_trivial] using hs
  rw [← hsym.orthogonal_range, Submodule.orthogonal_orthogonal] at hk
  obtain ⟨y, hy⟩ := hk
  refine ⟨y.ofLp, ?_⟩
  change WithLp.toLp 2 (G.mulVec y.ofLp) = WithLp.toLp 2 (1 : Vec n) at hy
  exact WithLp.toLp_injective 2 hy

private lemma quadratic_cauchy (A B C : ℝ) (hC : 0 ≤ C)
    (hquad : ∀ t : ℝ, 0 ≤ A + 2*t*B + t^2*C) : B^2 ≤ A*(C+1) := by
  have hd : 0 < C+1 := by linarith
  let t := -B/(C+1)
  have hq : 0 ≤ A + 2*t*B + t^2*(C+1) := by
    have hh := hquad t
    nlinarith [sq_nonneg t]
  have hident : A + 2*t*B + t^2*(C+1) = A - B^2/(C+1) := by
    dsimp [t]
    field_simp
    ring
  rw [hident] at hq
  have hh : B^2/(C+1) ≤ A := by linarith
  exact (div_le_iff₀ hd).mp hh

private lemma psd_cauchy_regularized {n : ℕ} (G : GramMat n) (hG : G.PosSemidef)
    (x y : Vec n) : (x ⬝ᵥ G.mulVec y)^2 ≤ (x ⬝ᵥ G.mulVec x) * ((y ⬝ᵥ G.mulVec y)+1) := by
  have hs : x ⬝ᵥ G.mulVec y = y ⬝ᵥ G.mulVec x := by
    have hh := hG.isHermitian.star_dotProduct_mulVec_comm x y
    simpa [Pi.star_def, star_trivial] using hh
  have hc : 0 ≤ y ⬝ᵥ G.mulVec y := by
    have hh := hG.dotProduct_mulVec_nonneg y
    simpa [Pi.star_def, star_trivial] using hh
  apply quadratic_cauchy _ _ _ hc
  intro t
  have hh := hG.dotProduct_mulVec_nonneg (x + t • y)
  simp only [Pi.star_def, star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hh
  rw [← hs] at hh
  nlinarith

private def allOnes {n : ℕ} : GramMat n := Matrix.vecMulVec (1 : Vec n) (1 : Vec n)

private lemma ones_mulVec {n : ℕ} (x : Vec n) : (allOnes : GramMat n).mulVec x = (∑ i, x i) • (1 : Vec n) := by
  ext i
  simp [allOnes, Matrix.mulVec, dotProduct, Matrix.vecMulVec, Finset.mul_sum]

private lemma feasible_descent {n d : ℕ} (K : Submodule ℝ (Vec n)) (G : GramMat n)
    (hdn : d < n) (hKdim : Module.finrank ℝ K = n-d-1)
    (hKsum : ∀ x ∈ K, ∑ i, x i = 0) (hG : galeFeasible K G)
    (hrank : G.rank = d+1) :
    ∃ t : ℝ, 0 < t ∧ galeFeasible K ((1+t) • G - t • allOnes) := by
  classical
  obtain ⟨y, hy⟩ := ones_in_range K G hdn hKdim hKsum hG hrank
  let C : ℝ := y ⬝ᵥ G.mulVec y
  have hC : 0 ≤ C := by
    have hh := hG.1.dotProduct_mulVec_nonneg y
    simpa [Pi.star_def, star_trivial, C] using hh
  let t : ℝ := 1 / (2 * (C+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have htc : t*(C+1) = 1/2 := by dsimp [t]; field_simp
  refine ⟨t, ht, ?_⟩
  have hj : (allOnes : GramMat n).PosSemidef := by
    have hh := Matrix.posSemidef_vecMulVec_star_self (1 : Vec n)
    simpa [allOnes, Pi.star_def, star_trivial] using hh
  constructor
  · apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · exact (hG.1.isHermitian.smul (by rfl)).sub (hj.isHermitian.smul (by rfl))
    · intro x
      have hx : 0 ≤ x ⬝ᵥ G.mulVec x := by
        have hh := hG.1.dotProduct_mulVec_nonneg x
        simpa [Pi.star_def, star_trivial] using hh
      have hcs := psd_cauchy_regularized G hG.1 x y
      rw [hy, dotProduct_one] at hcs
      have hc' : y ⬝ᵥ (1 : Vec n) = C := by dsimp [C]; rw [hy]
      rw [hc'] at hcs
      have hineq := mul_le_mul_of_nonneg_left hcs (le_of_lt ht)
      have hprod : 0 ≤ (1+t) * (x ⬝ᵥ G.mulVec x) - t * (∑ i, x i)^2 := by
        have hh := congrArg (fun z : ℝ => z * (x ⬝ᵥ G.mulVec x)) htc
        nlinarith [mul_nonneg (le_of_lt ht) hx, hh]
      simp only [Pi.star_def, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, ones_mulVec, dotProduct_one]
      simpa [pow_two, mul_assoc] using hprod
  · constructor
    · intro i
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hjdiag : (allOnes : GramMat n) i i = 1 := by simp [allOnes, Matrix.vecMulVec]
      rw [hjdiag, hG.2.1 i]
      ring
    · intro x hx
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hG.2.2 x hx, ones_mulVec, hKsum x hx]
      simp

private lemma descent_strict {n : ℕ} (K : Submodule ℝ (Vec n)) (G : GramMat n)
    (f : ℝ → ℝ) (B : Set ℝ) (t : ℝ) (ht : 0 < t)
    (hB : B = Set.Icc (-1) 1 ∨ B = Set.Ico (-1) 1)
    (hm : StrictMonoOn f B) (hG : galeFeasible K G) (hGB : beforeContact G B)
    (hH : galeFeasible K ((1+t) • G - t • allOnes)) (hrank : 2 ≤ G.rank) :
    beforeContact ((1+t) • G - t • allOnes) B ∧
    galeCost f ((1+t) • G - t • allOnes) < galeCost f G := by
  classical
  let H : GramMat n := (1+t) • G - t • allOnes
  have hentry (i j : Fin n) : H i j = (1+t)*G i j-t := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hh : (allOnes : GramMat n) i j = 1 := by simp [allOnes, Matrix.vecMulVec]
    rw [hh, mul_one]
  have hle (i j : Fin n) : H i j ≤ G i j := by
    rw [hentry]
    have hh := (abs_le.mp (feasible_entry_bound K G hG i j)).2
    nlinarith
  have hbefore : beforeContact H B := by
    intro i j hij
    have hlo := (abs_le.mp (feasible_entry_bound K H hH i j)).1
    have hup := hle i j
    rcases hB with rfl | rfl
    · exact ⟨hlo, le_trans hup (hGB i j hij).2⟩
    · exact ⟨hlo, lt_of_le_of_lt hup (hGB i j hij).2⟩
  obtain ⟨i₀,j₀,hij,hstrict⟩ := rank_two_has_strict_edge K G hG hrank
  have hlt : H i₀ j₀ < G i₀ j₀ := by rw [hentry]; nlinarith
  have hcostlt : galeCost f H < galeCost f G := by
    unfold galeCost
    apply Finset.sum_lt_sum
    · intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hij := (Finset.mem_filter.mp hj).2
      exact hm.monotoneOn (hbefore i j hij) (hGB i j hij) (hle i j)
    · refine ⟨i₀, Finset.mem_univ _, ?_⟩
      apply Finset.sum_lt_sum
      · intro j hj
        have hij := (Finset.mem_filter.mp hj).2
        exact hm.monotoneOn (hbefore i₀ j hij) (hGB i₀ j hij) (hle i₀ j)
      · exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,
          hm (hbefore i₀ j₀ hij) (hGB i₀ j₀ hij) hlt⟩
  exact ⟨hbefore, hcostlt⟩

theorem verifiedM133 : M133 := by
  classical
  intro n d K f B hd hdn hKdim hKsum hB hf hm hconv hex
  obtain ⟨H,hH,hHB⟩ := hex
  have hexmin : ∃ G, galeFeasible K G ∧ beforeContact G B ∧
      ∀ W, galeFeasible K W → beforeContact W B → galeCost f G ≤ galeCost f W := by
    rcases hB with hclosed | ⟨hopen,hlim⟩
    · subst B
      obtain ⟨G,hG,hmin⟩ := exists_minimizer_closed K f hf ⟨H,hH⟩
      refine ⟨G,hG,?_,?_⟩
      · intro i j hij
        exact abs_le.mp (feasible_entry_bound K G hG i j)
      · intro W hW hWB
        exact hmin W hW
    · subst B
      exact exists_minimizer_singular K f hf hm hlim H hH hHB
  obtain ⟨G,hG,hGB,hmin⟩ := hexmin
  have hrank : G.rank ≤ d := by
    have hb := feasible_rank_bound K G hdn hKdim hG
    by_contra hn
    have heq : G.rank = d+1 := by omega
    have htwi : 2 ≤ G.rank := by omega
    obtain ⟨t,ht,hH⟩ := feasible_descent K G hdn hKdim hKsum hG heq
    have hB' : B = Set.Icc (-1) 1 ∨ B = Set.Ico (-1) 1 := by
      rcases hB with h | ⟨h,_⟩
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨hHB',hstrict⟩ := descent_strict K G f B t ht hB' hm hG hGB hH htwi
    have hh := hmin ((1+t) • G - t • allOnes) hH hHB'
    linarith
  exact ⟨G,hG,hGB,hrank,minimizer_unique K B f hconv G hG hGB hmin⟩

end Sphere.Proofs
