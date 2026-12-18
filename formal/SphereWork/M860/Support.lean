import SphereWork.M860.Dimension

/-!
# Supports of vectors and subspaces in the configuration kernel

The absence of antipodal pairs rules out support on two vertices. The
four-point hypothesis makes the kernel on any four vertices one-dimensional.
-/

namespace Sphere.Proofs.M860
open Sphere.Tasks Module
open scoped RealInnerProductSpace

noncomputable section

def relation (X : V) (w : W) : Prop := (∑ i, w i • X i) = 0

theorem family_sym {X : V} {M : Op} (h : M ∈ family X) : Sym M := by
  obtain ⟨a,_,rfl⟩ := family_mem h
  exact stress_sym X a

theorem family_relation {X : V} (hx : smallSeven X) {M : Op} (hm : M ∈ family X)
    (v : W) : relation X (M v) := by
  obtain ⟨a,ha,rfl⟩ := family_mem hm
  unfold relation
  apply PiLp.ext
  intro k
  let e : E := EuclideanSpace.single k 1
  have hk (x : E) : ⟪e,x⟫ = x k := by simp [e,EuclideanSpace.inner_single_left]
  have hz : stress X a v ⬝ᵥ coords X k = 0 := by
    rw [stress_sym X a,coord_in hx.1 ha,dotProduct_zero]
  rw [← hk,inner_sum]
  simp only [hk,PiLp.zero_apply]
  exact hz

private theorem sum_subset {X : V} {w : W} (hw : relation X w) {S : Finset I}
    (hs : ∀ i, i ∉ S → w i = 0) : (∑ i ∈ S, w i • X i) = 0 := by
  rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hs i hi,zero_smul])]
  exact hw

private theorem no_pair (hM : M855) {X : V} (hx : smallSeven X) {i j : I} (hne : i ≠ j)
    {a b : ℝ} (h : a • X i + b • X j = 0) : a = 0 ∧ b = 0 := by
  let t := ⟪X i,X j⟫
  have hlt : -1 < t ∧ t < 1 := by
    have h : t ∈ InnerValues X ∧ t ≤ sevenCut := by
      rcases lt_or_gt_of_ne hne with hij|hij
      · exact ⟨⟨i,j,hij,rfl⟩, hx.2.1 i j hij⟩
      · unfold t
        rw [real_inner_comm]
        exact ⟨⟨j,i,hij,rfl⟩, hx.2.1 j i hij⟩
    have hlow := (hM X hx).1 t h.1
    have hhigh := h.2
    unfold sevenCut at hhigh
    constructor <;> linarith
  have hi := congrArg (fun v => ⟪X i,v⟫) h
  have hj := congrArg (fun v => ⟪X j,v⟫) h
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right,real_inner_self_eq_norm_sq,
    hx.1.2,one_pow,mul_one,real_inner_comm (X i) (X j)] at hi hj
  change a + b * t = 0 at hi
  change a * t + b = 0 at hj
  have hn : (1-t)*(1+t) ≠ 0 :=
    mul_ne_zero (by linarith [hlt.2]) (by linarith [hlt.1])
  have hb : b * ((1-t)*(1+t)) = 0 := by
    linarith only [hj,congrArg (fun x => x*t) hi]
  have hb' := (mul_eq_zero.mp hb).resolve_right hn
  exact ⟨by simpa [hb'] using hi,hb'⟩

theorem support_three (hM : M855) {X : V} (hx : smallSeven X) {w : W}
    (hw : relation X w) (hn : w ≠ 0) {S : Finset I}
    (hs : ∀ i, i ∉ S → w i = 0) : 3 ≤ S.card := by
  by_contra! h
  obtain ⟨T,ht,_,hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
    (show S.card ≤ 2 by omega) (by decide : 2 ≤ (Finset.univ : Finset I).card)
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hT
  have hzero (k) (hk : k ∉ ({i,j} : Finset I)) := hs k (fun h => hk (ht h))
  have hz := sum_subset hw hzero
  rw [Finset.sum_pair hij] at hz
  obtain ⟨hi,hj⟩ := no_pair hM hx hij hz
  apply hn
  funext k
  by_cases hk : k ∈ ({i,j} : Finset I)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hi
    · exact hj
  exact hzero k hk

theorem support_five (hM : M855) {X : V} (hx : smallSeven X)
    (P : Submodule ℝ W) (hd : 2 ≤ finrank ℝ P) (hp : ∀ w ∈ P, relation X w)
    {S : Finset I} (hs : ∀ w ∈ P, ∀ i, i ∉ S → w i = 0) : 5 ≤ S.card := by
  by_contra! h
  obtain ⟨T,ht,_,hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
    (show S.card ≤ 4 by omega) (by decide : 4 ≤ (Finset.univ : Finset I).card)
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
  let i : Fin 4 → I := fun k => (e k).val
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  let r : P →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.pi fun k =>
    (LinearMap.proj (i k)).domRestrict P
  have hinj : Function.Injective r := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro w hw
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ T
    · obtain ⟨k,hk⟩ := e.surjective ⟨j,hj⟩
      have he : i k = j := congrArg Subtype.val hk
      rw [← he]
      exact congrFun (LinearMap.mem_ker.mp hw) k
    · exact hs w w.property j (fun h => hj (ht h))
  let F := Fintype.linearCombination ℝ (X ∘ i)
  have hsub : r.range ≤ F.ker := by
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    calc
      _ = ∑ j : T, w.val j • X j := e.sum_comp (fun j : T => w.val j • X j)
      _ = ∑ j ∈ T, w.val j • X j := Finset.sum_coe_sort T (fun j => w.val j • X j)
      _ = 0 := sum_subset (hp w w.property) fun j hj =>
        hs w w.property j fun h => hj (ht h)
  have hle := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hinj] at hle
  have hr : F.range = ⊤ := (Fintype.range_linearCombination ℝ (X ∘ i)).trans
    ((hM X hx).2.1 i hi)
  have hrank := F.finrank_range_add_finrank_ker
  rw [hr,finrank_top,show finrank ℝ E = 3 from finrank_euclideanSpace_fin] at hrank
  have hd4 : finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  omega

end
end Sphere.Proofs.M860
