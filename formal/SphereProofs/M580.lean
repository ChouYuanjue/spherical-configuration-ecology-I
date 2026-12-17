import SphereTasks.Part3
import SphereTasks.Part5
import SphereWork.M580.CanonicalRank

namespace Sphere.Proofs

open Sphere Sphere.Tasks Sphere.Proofs.M580Work Filter
open scoped Topology

private theorem jointQ_lt_rational : jointQ < (8:ℝ)/25 := by
  unfold jointQ
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have hs : Real.sqrt 17 ≤ 17/4 := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (by positivity : 0 < Real.sqrt 17+17/4)
    nlinarith only [hh,hsq]
  linarith

theorem verifiedM580 (hM351 : M351) (hM572 : M572) (hM576 : M576) : M580 := by
  classical
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε < 1/75 :=
    (gt_mem_nhds (show (0:ℝ) < 1/75 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [hsmall,hpos] with ε hε hε0
  let q : ℝ := 1/3-ε
  change ∀ X, AsZ X q → (activeAt X q).ncard = 12 ∧ centeredContactRank X q = 9
  intro X hZ
  have hlo : (8:ℝ)/25 < q := by dsimp [q]; linarith
  have hhi : q < 1/3 := by dsimp [q]; exact sub_lt_self _ hε0
  have hcfg : Configuration X :=
    ((hM351.1 q (jointQ_lt_rational.trans hlo).le hhi.le).2 X hZ).1.1
  obtain ⟨Q,a,b,hab,hb,hprod,hsum,hrange⟩ := hZ
  let p := Real.sqrt ((1-a^2)/2)
  let r := Real.sqrt ((1-b^2)/2)
  have hd : ZData q a b p r := zData_near hlo hhi hab hb hprod hsum
  let u := baseU a p
  let v := baseV b r
  let Z := canonicalPoints u v
  have hf : BaseFacts q u v := baseFacts hd
  have hu (i : Fin 3) : u i = Real.sqrt (![ (1-a^2)/2,(1-a^2)/2,a^2] i) := by
    fin_cases i <;> simp [u,baseU,p,Real.sqrt_sq_eq_abs,abs_of_pos hd.apos]
  have hv (i : Fin 3) : v i = Real.sqrt (![ (1-b^2)/2,(1-b^2)/2,b^2] i) := by
    fin_cases i <;> simp [v,baseV,r,Real.sqrt_sq_eq_abs,abs_of_pos hd.bpos]
  have hzr : Set.range Z = Set.range (fun i => Q (X i)) :=
    (canonical_range u v _ _ hu hv).trans hrange.symm
  have wit (i : Fin 8) : ∃ j : Fin 8, Z j = Q (X i) := by
    have hmem : Q (X i) ∈ Set.range (fun j => Q (X j)) := ⟨i,rfl⟩
    rw [← hzr] at hmem
    exact hmem
  choose g hg using wit
  have hg_inj : Function.Injective g := by
    intro i j he
    apply hcfg.1
    apply Q.injective
    rw [← hg i,← hg j,he]
  let e := Equiv.ofBijective g ⟨hg_inj,Finite.surjective_of_injective hg_inj⟩
  let σ := e.symm
  have hY (i : Fin 8) : Z i = Q (X (σ i)) := by
    have h := hg (σ i)
    have hge : g (σ i) = i := e.apply_symm_apply i
    rwa [hge] at h
  exact ⟨(active_ncard_relabel Q σ hY q).symm.trans
      (canonical_ncard hlo hd.qpos hf.prod hf.uupper hf.vupper hf.unorm hf.vnorm),
    (rank_relabel Q σ hY q).symm.trans (canonical_rank_eq_nine hlo hd)⟩

end Sphere.Proofs
