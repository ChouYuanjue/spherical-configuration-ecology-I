import SphereWork.M624.Expansion

/-! # Passage to the limit, with the tuning parameter in a compact interval -/

namespace Sphere.Proofs.M624
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology
noncomputable section

theorem base_limit (hM : M621) {a b : ℝ} (ha : 0 < a)
    {L c : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hc : ∀ n, c n ∈ Icc a b) :
    Tendsto (fun n => Energy (dot (tunedPent (L n) (c n) 0)) bipyramid)
      atTop (𝓝 (Energy (dot invOne) bipyramid)) := by
  unfold Energy dot
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
  have hu := edge_le (Finset.mem_filter.mp hj).2
  simp only [tuned_eq]
  simpa using (tendsto_const_nhds (x := invOne ⟪bipyramid i,bipyramid j⟫)).add
    (perturb_limit hM ha hL hc hu (by decide : 0 ≤ 3))

theorem inv_le_energy {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (hb : 0 < balancePent L c)
    (Y : V) : Energy (dot invOne) Y ≤ Energy (dot (tunedPent L c 0)) Y := by
  unfold Energy dot
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [tuned_eq]
  exact le_add_of_nonneg_right (perturb_nonneg hL hc hb _ _)

private def term (i j : I) (p : (ℝ × ℝ × ℝ × ℝ) × ℝ × V × V) : ℝ :=
  let Z := p.2.2.1
  let w := p.2.2.2
  tailTerm p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
    (edgeD bipyramid Z i j) (secondEdge bipyramid Z w i j) (crossEdge Z w i j)
    ⟪w i,w j⟫ (q bipyramid w i j) p.2.1

private theorem term_cont (i j : I) : Continuous (term i j) := by
  unfold term tailTerm q secondEdge crossEdge edgeD
  fun_prop

private theorem edge_limit (hM : M621) {a b : ℝ} (ha : 0 < a)
    {L c : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hc : ∀ n, c n ∈ Icc a b)
    {r : ℕ → ℝ} {Y Z w : ℕ → V} {A B : V} (hr : Tendsto r atTop (𝓝 0))
    (hZ : Tendsto Z atTop (𝓝 A)) (hw : Tendsto w atTop (𝓝 B))
    (hY : Tendsto Y atTop (𝓝 bipyramid)) {i j : I} (hij : i < j) :
    Tendsto (fun n => remainder (L n) (c n) (r n) (Z n) (w n) (Y n) i j)
      atTop (𝓝 (fourth bipyramid A B i j)) := by
  let u := ⟪bipyramid i,bipyramid j⟫
  have hu : u ≤ pentCos := edge_le hij
  have ht : u < 1 := hu.trans_lt c1_lt
  let f := fun n => tunedPent (L n) (c n) 0
  have hd : Tendsto (fun n => deriv (f n) u) atTop (𝓝 (deriv invOne u)) := by
    simp only [f,tuned_first _ _ ht]
    simpa using (tendsto_const_nhds (x := deriv invOne u)).add
      (perturb_limit hM ha hL hc hu (by decide : 1 ≤ 3))
  have hg : Tendsto (fun n => iteratedDeriv 2 (f n) u) atTop (𝓝 (iteratedDeriv 2 invOne u)) := by
    simp only [f,tuned_second _ _ ht]
    simpa using (tendsto_const_nhds (x := iteratedDeriv 2 invOne u)).add
      (perturb_limit hM ha hL hc hu (by decide : 2 ≤ 3))
  have he : Tendsto (fun n => cubic (L n) (c n) u) atTop (𝓝 (invOne u ^ 4)) := by
    simpa [cubic] using (tendsto_const_nhds (x := invOne u ^ 4)).add
      ((perturb_limit hM ha hL hc hu (by decide : 3 ≤ 3)).div_const 6)
  have hk := (tendsto_const_nhds (x := invOne u ^ 4)).mul
    ((invOne_hasDerivAt ht.ne).continuousAt.tendsto.comp
      ((hY.apply_nhds i).inner (𝕜 := ℝ) (hY.apply_nhds j)))
  have h := ((term_cont i j).tendsto _).comp
    ((hd.prodMk_nhds (hg.prodMk_nhds (he.prodMk_nhds hk))).prodMk_nhds
      (hr.prodMk_nhds (hZ.prodMk_nhds hw)))
  have heq : fourth bipyramid A B i j =
      term i j ((deriv invOne u,iteratedDeriv 2 invOne u,invOne u ^ 4,invOne u ^ 4*invOne u),
        0,A,B) := by
    simp only [fourth,term,tailTerm,u]
    ring
  rw [heq]
  exact h

theorem remainder_limit (hM : M621) {a b : ℝ} (ha : 0 < a)
    {L c : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hc : ∀ n, c n ∈ Icc a b)
    {r : ℕ → ℝ} {Y Z w : ℕ → V} {A B : V} (hr : Tendsto r atTop (𝓝 0))
    (hZ : Tendsto Z atTop (𝓝 A)) (hw : Tendsto w atTop (𝓝 B))
    (hY : Tendsto Y atTop (𝓝 bipyramid)) :
    Tendsto (fun n => edgeSum (remainder (L n) (c n) (r n) (Z n) (w n) (Y n)))
      atTop (𝓝 (edgeSum (fourth bipyramid A B))) := by
  unfold edgeSum
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
  exact edge_limit hM ha hL hc hr hZ hw hY (Finset.mem_filter.mp hj).2

end
end Sphere.Proofs.M624
