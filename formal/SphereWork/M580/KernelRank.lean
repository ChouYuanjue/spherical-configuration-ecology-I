import SphereWork.M580.FourierBridge

namespace Sphere.Proofs.M580Work

open Sphere Sphere.Tasks Module
open scoped BigOperators RealInnerProductSpace

noncomputable section

abbrev ModeParameters := SignGroup → ℝ

def specialModes (A : Profile) (t : ModeParameters) : SignGroup → Profile × Profile :=
  Fin.cases (trivialMode (t 0)) (fun j : Fin 3 => rotationalMode A j (t j.succ))

def readParameters (A : Profile) (w : SignGroup → Profile × Profile) : ModeParameters :=
  Fin.cases ((w 0).1 0)
    (fun j : Fin 3 => (w j.succ).1 (nextCoord j) / A (prevCoord j)^2)

@[simp] theorem special_zero (A : Profile) (t : ModeParameters) :
    specialModes A t 0 = trivialMode (t 0) := rfl

@[simp] theorem special_succ (A : Profile) (t : ModeParameters) (j : Fin 3) :
    specialModes A t j.succ = rotationalMode A j (t j.succ) := rfl

@[simp] theorem read_zero (A : Profile) (w : SignGroup → Profile × Profile) :
    readParameters A w 0 = (w 0).1 0 := rfl

@[simp] theorem read_succ (A : Profile) (w : SignGroup → Profile × Profile) (j : Fin 3) :
    readParameters A w j.succ = (w j.succ).1 (nextCoord j) / A (prevCoord j)^2 := rfl

private theorem away_coords (j : Fin 3) : nextCoord j ≠ prevCoord j := by
  fin_cases j <;> norm_num [nextCoord,prevCoord]

theorem read_special (A : Profile) (hA : ∀ i, A i ≠ 0) (t : ModeParameters) :
    readParameters A (specialModes A t) = t := by
  funext k
  refine Fin.cases (motive := fun k => readParameters A (specialModes A t) k = t k)
    ?_ (fun j => ?_) k
  · simp [trivialMode]
  · simp [rotationalMode]
    field_simp [hA (prevCoord j)] <;> ring

def specialLinear (A : Profile) : ModeParameters →ₗ[ℝ] (SignGroup → Profile × Profile) where
  toFun := specialModes A
  map_add' f g := by
    funext k
    refine Fin.cases (motive := fun k => specialModes A (f+g) k =
        (specialModes A f+specialModes A g) k) ?_ (fun j => ?_) k
    · rw [special_zero]
      apply Prod.ext <;> funext i <;>
        fin_cases i <;> simp [trivialMode] <;> ring
    · rw [special_succ]
      have hne := away_coords j
      apply Prod.ext <;> funext i <;>
        by_cases hm : i = nextCoord j <;> by_cases hn : i = prevCoord j <;>
        simp [rotationalMode,hm,hn,hne,hne.symm] <;> ring
  map_smul' c f := by
    funext k
    refine Fin.cases (motive := fun k => specialModes A (c • f) k =
        (c • specialModes A f) k) ?_ (fun j => ?_) k
    · rw [special_zero]
      apply Prod.ext <;> funext i <;>
        fin_cases i <;> simp [trivialMode] <;> ring
    · rw [special_succ]
      have hne := away_coords j
      apply Prod.ext <;> funext i <;>
        by_cases hm : i = nextCoord j <;> by_cases hn : i = prevCoord j <;>
        simp [rotationalMode,hm,hn,hne,hne.symm] <;> ring

def baseU (a p : ℝ) : Profile := ![p,p,a]
def baseV (b r : ℝ) : Profile := ![r,r,b]

structure BaseFacts (q : ℝ) (u v : Profile) : Prop where
  upos : ∀ i, 0 < u i
  vpos : ∀ i, 0 < v i
  prod : ∀ i, u i*v i = q
  une : ∀ i, u i ≠ v i
  uupper : ∀ i, u i^2 < 3/5
  vupper : ∀ i, v i^2 < 3/5
  unorm : u 0^2+u 1^2+u 2^2 = 1
  vnorm : v 0^2+v 1^2+v 2^2 = 1

theorem baseFacts {q a b p r : ℝ} (hd : ZData q a b p r) : BaseFacts q (baseU a p) (baseV b r) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [baseU,hd.ppos,hd.apos]
  · intro i
    fin_cases i <;> simp [baseV,hd.rpos,hd.bpos]
  · intro i
    fin_cases i <;> simp [baseU,baseV,hd.pr,hd.ab]
  · intro i
    fin_cases i <;> simp [baseU,baseV,hd.pnu,hd.anu]
  · intro i
    fin_cases i <;> simp [baseU,hd.psq,hd.aupper] <;>
      nlinarith only [sq_nonneg a]
  · intro i
    fin_cases i <;> simp [baseV,hd.rsq,hd.bupper] <;>
      nlinarith only [sq_nonneg b]
  · simp [baseU,hd.psq] <;> ring
  · simp [baseV,hd.rsq] <;> ring

theorem specialKernel {q a b p r : ℝ} (hd : ZData q a b p r) (t : ModeParameters) :
    ∀ k, modeKernel (baseU a p) (baseV b r) k (specialModes (baseU a p) t k) := by
  intro k
  have hf := baseFacts hd
  refine Fin.cases (motive := fun k => modeKernel (baseU a p) (baseV b r) k
    (specialModes (baseU a p) t k)) ?_ (fun j => ?_) k
  · exact (trivial_mode_kernel hd _).mpr ⟨t 0,rfl⟩
  · exact (nontrivial_mode_kernel (fun i => (hf.upos i).ne') hf.prod j (hf.une j) _).mpr
      ⟨t j.succ,rfl⟩

theorem reconstruct_good_modes {q a b p r : ℝ} (hd : ZData q a b p r)
    (z : SignGroup → Profile × Profile)
    (hz : ∀ k, modeKernel (baseU a p) (baseV b r) k (z k)) :
    specialModes (baseU a p) (readParameters (baseU a p) z) = z := by
  have hf := baseFacts hd
  funext k
  refine Fin.cases (motive := fun k => specialModes (baseU a p)
    (readParameters (baseU a p) z) k = z k) ?_ (fun j => ?_) k
  · obtain ⟨t,ht⟩ := (trivial_mode_kernel hd (z 0)).mp (hz 0)
    rw [special_zero,read_zero,ht]
    rfl
  · obtain ⟨t,ht⟩ := (nontrivial_mode_kernel (fun i => (hf.upos i).ne') hf.prod j
      (hf.une j) (z j.succ)).mp (hz j.succ)
    rw [special_succ,read_succ,ht]
    have e : ((rotationalMode (baseU a p) j t).1 (nextCoord j)) /
        (baseU a p (prevCoord j))^2 = t := by
      simp [rotationalMode]
      field_simp [(hf.upos (prevCoord j)).ne'] <;> ring
    rw [e]

theorem canonical_ker_dim {q a b p r : ℝ} (hlo : (8:ℝ)/25 < q)
    (hd : ZData q a b p r) :
    finrank ℝ (activeMap (canonicalPoints (baseU a p) (baseV b r)) q).ker = 4 := by
  let u := baseU a p
  let v := baseV b r
  let X := canonicalPoints u v
  let G := activeMap X q
  have hf : BaseFacts q u v := baseFacts hd
  let eqVel := physicalVelEquiv (fun i => (hf.upos i).ne') (fun i => (hf.vpos i).ne')
  let raw : ModeParameters →ₗ[ℝ] Points 8 :=
    eqVel.toLinearMap.comp (modesEquiv.symm.toLinearMap.comp (specialLinear u))
  have hraw (t : ModeParameters) : raw t = physicalVel u v (restoreModes (specialModes u t)) := rfl
  have hcon (t : ModeParameters) : raw t ∈ (constraintMap X).ker := by
    rw [constraint_ker,hraw]
    refine ⟨(tangent_modes u v _).mpr ?_,(centered_modes u v _).mpr ?_⟩
    · intro k
      have h := specialKernel hd t k
      have e := congrFun (modeAt_restore (specialModes u t)) k
      rw [e]
      exact ⟨h.1,h.2.1⟩
    · intro j
      have h := specialKernel hd t j.succ
      have e := congrFun (modeAt_restore (specialModes u t)) j.succ
      rw [e]
      exact h.2.2.1 j rfl
  let cut : ModeParameters →ₗ[ℝ] (constraintMap X).ker :=
    raw.codRestrict _ hcon
  have hact (t : ModeParameters) : cut t ∈ G.ker := by
    rw [LinearMap.mem_ker]
    funext e
    obtain ⟨⟨h,j⟩,rfl⟩ :=
      canonicalEdge_surj hlo hd.qpos hf.prod hf.uupper hf.vupper hf.unorm hf.vnorm e
    change edgeD X (raw t) (topIndex h) (botIndex (shift h j.succ)) = 0
    rw [hraw]
    apply (edges_kernel_modes hd.qpos.ne' hf.prod _).mpr _ h j
    intro k i
    have hm := specialKernel hd t k
    rw [congrFun (modeAt_restore (specialModes u t)) k]
    exact hm.2.2.2 i
  let gen : ModeParameters →ₗ[ℝ] G.ker := cut.codRestrict _ hact
  have hunwrap (t : ModeParameters) : (gen t).val.val = raw t := rfl
  have hgInj : Function.Injective gen := by
    intro t s e
    have he := congrArg (fun x : G.ker => x.val.val) e
    rw [hunwrap,hunwrap,hraw,hraw] at he
    have he1 := congrArg (relativeVel u v) he
    rw [relative_physical (fun i => (hf.upos i).ne') (fun i => (hf.vpos i).ne'),
      relative_physical (fun i => (hf.upos i).ne') (fun i => (hf.vpos i).ne')] at he1
    have he2 := congrArg modeAt he1
    rw [modeAt_restore,modeAt_restore] at he2
    have he3 := congrArg (readParameters u) he2
    simpa only [read_special u (fun i => (hf.upos i).ne')] using he3
  have hgSurj : Function.Surjective gen := by
    intro y
    let w := relativeVel u v y.val.val
    have hy : physicalVel u v w = y.val.val :=
      physical_relative (fun i => (hf.upos i).ne') (fun i => (hf.vpos i).ne') _
    obtain ⟨ht,hc⟩ := (constraint_ker X y.val.val).mp y.val.property
    have htan := (tangent_modes u v w).mp (by rw [hy]; exact ht)
    have hcent := (centered_modes u v w).mp (by rw [hy]; exact hc)
    have hed : ∀ (h : SignGroup) (j : Fin 3), edgeD X (physicalVel u v w)
        (topIndex h) (botIndex (shift h j.succ)) = 0 := by
      intro h j
      have he := congrFun (LinearMap.mem_ker.mp y.property)
        (canonicalEdge hd.qpos hf.prod (h,j))
      rw [hy]
      exact he
    have hm := (edges_kernel_modes hd.qpos.ne' hf.prod w).mp hed
    let a₀ := modeAt w
    have hGood (k : SignGroup) : modeKernel u v k (a₀ k) := by
      refine ⟨(htan k).1,(htan k).2,?_,hm k⟩
      intro j h
      subst k
      exact hcent j
    refine ⟨readParameters u a₀,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [hunwrap,hraw,reconstruct_good_modes hd a₀ hGood]
    change physicalVel u v (restoreModes (modeAt w)) = y.val.val
    rw [restore_modeAt,hy]
  let e := LinearEquiv.ofBijective gen ⟨hgInj,hgSurj⟩
  simpa [ModeParameters,SignGroup,finrank_pi_fintype] using e.finrank_eq.symm

end

end Sphere.Proofs.M580Work
