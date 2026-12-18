import SphereWork.M618.Edges
import SphereWork.M618.Orbits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology

lemma spoke_distinct {i j : Fin 5} (h : i ≠ j) :
    2*sin (2*θ i.val) ≠ 2*sin (2*θ j.val) := by
  intro he
  obtain ⟨m,hm|hm⟩ := sin_eq_sin_iff.mp (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
  · have e : 4*(j.val:ℝ) = 10*m + 4*(i.val:ℝ) := by
      apply mul_right_cancel₀ pi_ne_zero
      unfold θ step at hm
      linear_combination 5*hm
    have e' : 4*(j.val:ℤ) = 10*m + 4*(i.val:ℤ) := by exact_mod_cast e
    omega
  · have e : 4*(j.val:ℝ) = 10*m + 5 - 4*(i.val:ℝ) := by
      apply mul_right_cancel₀ pi_ne_zero
      unfold θ step at hm
      linear_combination 5*hm
    have e' : 4*(j.val:ℤ) = 10*m + 5 - 4*(i.val:ℤ) := by exact_mod_cast e
    omega

def ringRep (k : ℕ) (i : Fin 5) : Prop :=
  (k = 1 ∧ i.val ≤ 2) ∨ (k = 2 ∧ (i.val ≤ 1 ∨ i.val = 4))

lemma ring_distinct (h15 : M615) {i j : Fin 5} {k : ℕ}
    (hi : ringRep k i) (hj : ringRep k j) (h : i ≠ j) :
    2*ringSecond i.val k (π/2) ≠ 2*ringSecond j.val k (π/2) := by
  have ha : pentAmp k ≠ 0 := by
    rcases hi with ⟨rfl,_⟩|⟨rfl,_⟩
    · linarith [h15.1]
    · linarith [h15.2.1]
  intro he
  unfold ringSecond at he
  have e := mul_left_cancel₀ ha (add_left_cancel
    (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he))
  unfold ringRep at hi hj
  obtain ⟨m,hm|hm⟩ := cos_eq_cos_iff.mp e
  · have a : 8*(j.val:ℝ) = 10*m + 8*(i.val:ℝ) := by
      apply mul_right_cancel₀ pi_ne_zero
      linear_combination 5*hm
    have a' : 8*(j.val:ℤ) = 10*m + 8*(i.val:ℤ) := by exact_mod_cast a
    omega
  · have a : 8*(j.val:ℝ) + 8*(i.val:ℝ) + 8*k = 10*m + 10 := by
      apply mul_right_cancel₀ pi_ne_zero
      linear_combination 5*hm
    have a' : 8*(j.val:ℤ) + 8*(i.val:ℤ) + 8*k = 10*m + 10 := by exact_mod_cast a
    omega

variable {W : Family}

def entry (W : Family) (i : Fin 12) := edge W (reps i).1 (reps i).2

def group (i : Fin 12) : ℕ :=
  if i.val = 0 then 0 else if i.val ≤ 5 then 1 else if i.val ≤ 8 then 2 else 3

def baseVal (k : ℕ) : ℝ :=
  if k = 0 then -1 else if k = 1 then 0 else cos ((k-1 : ℕ)*step)

lemma base_distinct {i j : Fin 12} (hne : group i ≠ group j) :
    baseVal (group i) ≠ baseVal (group j) := by
  have hs : 0 < step := by unfold step; positivity
  have hd : 2*step < π := by unfold step; linarith [pi_pos]
  have hl : π/2 < 2*step := by unfold step; linarith [pi_pos]
  have hu : step < π/2 := by unfold step; linarith [pi_pos]
  have a := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 2*step by linarith) le_rfl hd
  have b := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π/2 by positivity) hd.le hl
  have c := cos_lt_cos_of_nonneg_of_le_pi hs.le (show π/2 ≤ π by linarith [pi_pos]) hu
  rw [cos_pi] at a
  rw [cos_pi_div_two] at b c
  have cases (u : Fin 12) : group u = 0 ∨ group u = 1 ∨ group u = 2 ∨ group u = 3 := by
    unfold group; split_ifs <;> simp
  rcases cases i with e|e|e|e <;> rcases cases j with d|d|d|d <;>
    rw [e,d] at hne ⊢ <;> norm_num at hne <;> norm_num [baseVal] <;> linarith

private theorem decode : ∀ i : Fin 12,
    (group i = 0 ∧ reps i = (0,1)) ∨
    (group i = 1 ∧ ∃ j : Fin 5, reps i = (0,pentRingIndex j.val)) ∨
    ((group i = 2 ∨ group i = 3) ∧ ∃ j : Fin 5,
      ringRep (group i-1) j ∧ reps i = (pentRingIndex j.val,pentRingIndex (j.val+(group i-1)))) := by
  unfold ringRep
  decide

private theorem reps_inj : Function.Injective reps := by
  intro i j
  exact (by decide : ∀ i j, reps i = reps j → i = j) i j

lemma entry_origin (i : Fin 12) {q : ℝ} {P : Param → ℝ}
    (h : reducedPent (halfBranch q) (W q) P) :
    entry W i (q,0) = baseVal (group i) := by
  change ⟪ray (W q) 0 (reps i).1,ray (W q) 0 (reps i).2⟫ = _
  rw [ray_zero h]
  rcases decode i with ⟨a,b⟩|⟨a,j,b⟩|⟨a,j,_,b⟩
  · rw [b,a]; norm_num [bipyramid,baseVal,dotCoordinates,xyz]
  · rw [b,a]
    simp only [ringPoint]
    simp [bipyramid,baseVal,dotCoordinates,xyz]
  · rw [b]
    simp only [ringPoint,dotCoordinates,xyz]
    have hh : group i ≠ 0 := by omega
    have hn : group i ≠ 1 := by omega
    rw [baseVal,ite_eq_right hh,ite_eq_right hn]
    have ht : θ (j.val+(group i-1)) = θ j.val + ((group i-1:ℕ):ℝ)*step := by
      simp [θ,add_mul]
    rw [ht]
    simp [cos_add,sin_add]
    linear_combination cos (((group i-1:ℕ):ℝ)*step) * sin_sq_add_cos_sq (θ j.val)

lemma entry_separated (hw : Reduced W) (h15 : M615) (i j : Fin 12) (hn : i ≠ j) :
    separated (entry W i) (entry W j) := by
  have ai : AnalyticAt ℝ (entry W i) 0 := hw.edge_analytic _ _
  have aj : AnalyticAt ℝ (entry W j) 0 := hw.edge_analytic _ _
  by_cases hg : group i = group j
  · have h0 : ∀ᶠ q in 𝓝 (0 : ℝ), entry W i (q,0) = entry W j (q,0) := by
      filter_upwards [hw.2] with q hq
      obtain ⟨_,h⟩ := hq
      rw [entry_origin i h,entry_origin j h,hg]
    apply separated.step (analytic_regular ai) (analytic_regular aj) h0
    have di := radial_analytic ai
    have dj := radial_analytic aj
    have ne := reps_inj.ne hn
    rcases decode i with ⟨a,b⟩|⟨a,u,b⟩|⟨a,u,hu,b⟩ <;>
      rcases decode j with ⟨c,d⟩|⟨c,v,d⟩|⟨c,v,hv,d⟩ <;> try omega
    · exact (ne (b.trans d.symm)).elim
    · apply separated.base di.continuousAt dj.continuousAt
      obtain ⟨_,h⟩ := hw.2.self_of_nhds
      unfold entry
      rw [b,d]
      exact fun e => spoke_distinct (i := u) (j := v)
        (fun he => ne (by rw [b,d,he])) ((edge_spoke h u.val).symm.trans
          (e.trans (edge_spoke h v.val)))
    · rw [← hg] at hv d
      have hk : group i-1 = 1 ∨ group i-1 = 2 := by omega
      apply separated.step (analytic_regular di) (analytic_regular dj)
      · filter_upwards [hw.2] with q hq
        obtain ⟨_,h⟩ := hq
        unfold entry
        rw [b,d]
        exact (edge_ring h _ _).trans (edge_ring h _ _).symm
      · apply separated.base (radial_analytic di).continuousAt (radial_analytic dj).continuousAt
        unfold entry
        rw [b,d]
        exact fun e => ring_distinct h15 hu hv (fun he => ne (by rw [b,d,he]))
          ((edge_second hw h15 u _ hk).symm.trans (e.trans (edge_second hw h15 v _ hk)))
  · apply separated.base ai.continuousAt aj.continuousAt
    obtain ⟨_,h⟩ := hw.2.self_of_nhds
    exact fun e => base_distinct hg ((entry_origin i h).symm.trans (e.trans (entry_origin j h)))

theorem ray_injective (hw : Reduced W) (h15 : M615) :
    ∀ᶠ x in 𝓝 (0 : Param), 0 < x.2 → Function.Injective (fun k => entry W k x) :=
  joint_injective _ (entry_separated hw h15)

end Sphere.Proofs.M618Work
