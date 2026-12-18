import SphereWork.M860.Incidence

/-!
# A low-dimensional row forces too many incidences

A vertex is called high when the possible rows of the stresses at that vertex
span at least two dimensions. To avoid normal forms for a pencil, we compare
the ranges of the sum and difference of two stresses. This puts each active
low row in the range of a stress vanishing at that same vertex. Symmetry then
forces that row to be supported entirely on the high vertices.
-/

namespace Sphere.Proofs.M860
open Sphere.Tasks Module
noncomputable section

def RankTwo (X : V) : Prop :=
  ∀ M ∈ family X, M ≠ 0 → finrank ℝ M.range = 2

private theorem proportional {P : Submodule ℝ W} (hd : finrank ℝ P ≤ 1)
    {u v : W} (hu : u ∈ P) (hv : v ∈ P) (hn : v ≠ 0) : ∃ c : ℝ, c • v = u := by
  have he : ℝ ∙ v = P := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) (by rwa [finrank_span_singleton hn])
  exact Submodule.mem_span_singleton.mp (he.symm ▸ hu)

private theorem vanishes {X : V} {M : Op} (hm : M ∈ family X)
    {i : I} (hz : M (one i) = 0) {w : W} (hw : w ∈ M.range) : w i = 0 := by
  obtain ⟨v,rfl⟩ := hw
  rw [← coord i (M v),family_sym hm,hz,dotProduct_zero]

private theorem active_low (hM : M855) {X : V} (hx : smallSeven X)
    (hh : (high X).card ≤ 3) (hr : RankTwo X) {M : Op} (hm : M ∈ family X) (hn : M ≠ 0) :
    ∃ i ∉ high X, M (one i) ≠ 0 := by
  by_contra! h
  have hk : ∀ w ∈ M.range, relation X w := by
    rintro _ ⟨v,rfl⟩
    exact family_relation hx hm v
  have h5 := support_five hM hx M.range (hr _ hm hn).ge hk (S := high X)
    (fun _ hw i hi => vanishes hm (h i hi) hw)
  omega

private theorem kills_low {X : V} (hd : 2 ≤ finrank ℝ (family X)) {i : I}
    (hi : i ∉ high X) : ∃ B ∈ family X, B ≠ 0 ∧ B (one i) = 0 := by
  let r : family X →ₗ[ℝ] W := (LinearMap.applyₗ (one i)).domRestrict (family X)
  have hr : finrank ℝ r.range ≤ 1 := by
    rw [show r.range = rows X i from LinearMap.range_domRestrict _ _]
    exact low_rank hi
  by_contra! h
  have hinj : Function.Injective r := by
    intro A B he
    apply Subtype.ext
    by_contra hne
    have hne' : A.val - B.val ≠ 0 := sub_ne_zero.mpr hne
    apply h _ ((family X).sub_mem A.property B.property) hne'
    exact sub_eq_zero.mpr he
  rw [LinearMap.finrank_range_of_inj hinj] at hr
  omega

/-- Two rank-two ranges containing the same independent pair coincide.
Here their difference contains the range of twice the second stress. -/
private theorem common_range {X : V} (hr : RankTwo X)
    {D B : Op} (hd : D ∈ family X) (hb : B ∈ family X) (hn : B ≠ 0)
    {i j : I} (hbi : B (one i) = 0) (hdj : D (one j) = 0)
    (hdi : D (one i) ≠ 0) (hbj : B (one j) ≠ 0) :
    D (one i) ∈ B.range := by
  let P := D + B
  let Q := D - B
  have hpi : P (one i) = D (one i) := by simp [P,hbi]
  have hqi : Q (one i) = D (one i) := by simp [Q,hbi]
  have hp : finrank ℝ P.range = 2 := by
    apply hr _ ((family X).add_mem hd hb)
    intro h
    exact hdi (hpi.symm.trans (LinearMap.congr_fun h _))
  have hq : finrank ℝ Q.range = 2 := by
    apply hr _ ((family X).sub_mem hd hb)
    intro h
    exact hdi (hqi.symm.trans (LinearMap.congr_fun h _))
  let L := P.range ⊓ Q.range
  have hu : D (one i) ∈ L := ⟨⟨one i,hpi⟩,⟨one i,hqi⟩⟩
  have hv : B (one j) ∈ L :=
    ⟨⟨one j,by simp [P,hdj]⟩,⟨-one j,by simp [Q,hdj]⟩⟩
  by_cases hl : finrank ℝ L ≤ 1
  · obtain ⟨c,hc⟩ := proportional hl hu hv hbj
    exact hc ▸ B.range.smul_mem c (B.mem_range_self (one j))
  have hpl : L = P.range := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have hql : L = Q.range := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  have hs : B.range ≤ L := by
    rintro _ ⟨v,rfl⟩
    have h₁ : P v ∈ L := hpl.symm ▸ P.mem_range_self v
    have h₂ : Q v ∈ L := hql.symm ▸ Q.mem_range_self v
    have he : B v = (2:ℝ)⁻¹ • (P v - Q v) := by
      funext k
      simp [P,Q]
      ring
    rw [he]
    exact L.smul_mem _ (L.sub_mem h₁ h₂)
  have he : B.range = L := Submodule.eq_of_le_of_finrank_le hs
    (by rw [hpl,hp,hr _ hb hn])
  exact he.symm ▸ hu

private theorem high_support (hM : M855) {X : V} (hx : smallSeven X)
    (hh : (high X).card ≤ 3) (hr : RankTwo X) (hd : 2 ≤ finrank ℝ (family X))
    {A : Op} (ha : A ∈ family X) {i : I} (hi : i ∉ high X) (hai : A (one i) ≠ 0) :
    ∀ k, k ∉ high X → A (one i) k = 0 := by
  obtain ⟨B,hb,hn,hbi⟩ := kills_low hd hi
  obtain ⟨j,hj,hbj⟩ := active_low hM hx hh hr hb hn
  obtain ⟨c,hc⟩ := proportional (low_rank hj) (row_mem ha j) (row_mem hb j) hbj
  let D := A - c • B
  have hD : D ∈ family X := (family X).sub_mem ha ((family X).smul_mem _ hb)
  have hdi : D (one i) = A (one i) := by simp [D,hbi]
  have hdj : D (one j) = 0 := by simp [D,hc]
  have hu := common_range hr hD hb hn hbi hdj (hdi.trans_ne hai) hbj
  rw [hdi] at hu
  intro k hk
  by_cases hbk : B (one k) = 0
  · exact vanishes hb hbk hu
  obtain ⟨d,hd⟩ := proportional (low_rank hk) (row_mem ha k) (row_mem hb k) hbk
  rw [flip (family_sym ha) i k,← hd,Pi.smul_apply,flip (family_sym hb) k i,hbi]
  simp

theorem too_many_edges (hM : M855) {X : V} (hx : smallSeven X)
    (hc : noCutVertex X) (hsmall : (repeatedEdges X).ncard ≤ 10)
    (hr : RankTwo X) (hd : 2 ≤ finrank ℝ (family X)) : False := by
  have hh := high_bound hM hx hc hsmall
  have hn : family X ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hd
    omega
  obtain ⟨A,ha,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨i,hi,hai⟩ := active_low hM hx hh hr ha hne
  have hz := high_support hM hx hh hr hd ha hi hai
  have hrel := family_relation hx ha (one i)
  have h3 := support_three hM hx hrel hai hz
  have hdegree := low_degree_bound hM hx hc hsmall h3 hi
  have h3' : 3 ≤ (neighbors X i).card := by
    apply support_three hM hx hrel hai
    intro j hj
    by_cases hji : j = i
    · subst j
      exact hz i hi
    by_contra hne
    exact hj (row_support ha hji hne)
  omega

end
end Sphere.Proofs.M860
