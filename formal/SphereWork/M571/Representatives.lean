import SphereWork.M571.Axis

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

lemma cap_copy {q : ℝ} {Y X : Points 8} (hy : centerCap q Y) (hx : X ∈ Copies Y) : centerCap q X := by
  obtain ⟨Q,σ,hσ⟩ := hx
  rw [show X = (fun i => Q (Y (σ i))) from funext hσ]
  refine ⟨⟨Q.injective.comp (hy.1.1.comp σ.injective), fun i => (Q.norm_map _).trans (hy.1.2 _)⟩,?_,?_⟩
  · change (∑ i, Q (Y (σ i)))=0
    rw [←map_sum,σ.sum_comp,hy.2.1,map_zero] <;> simp
  · intro i j hij
    rw [Q.inner_map_map]
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h | h
    · exact hy.2.2 _ _ h
    · rw [real_inner_comm];exact hy.2.2 _ _ h

lemma moment_copy {Y X : Points 8} (hx : X ∈ Copies Y) (k : ℕ) : moment X k = moment Y k :=
  Sphere.energy_eq_of_shape_eq _ (fun x y => by simp [dot,real_inner_comm x y])
    (fun Q x y => by simp [dot,Q.inner_map_map]) ((shape_eq_iff _ _).mpr hx)

lemma mean_cont : Continuous mean := by unfold mean;fun_prop
lemma alt_cont : Continuous alt := by unfold alt;fun_prop
lemma diagA_cont : Continuous diagA := by unfold diagA;fun_prop
lemma diagB_cont : Continuous diagB := by unfold diagB;fun_prop
lemma rc_cont (i : Fin 2) : Continuous (fun X : Points 8 => ringShift X i) := by
  unfold ringShift;fun_prop

lemma top_mean (θ : ℝ) : mean (ringShift (sqmodel θ) 0) = z0 • zunit := by
  ext i;fin_cases i <;> simp [mean,ringShift,sqmodel,zunit,xyz,PiLp.smul_apply,PiLp.add_apply] <;> ring

lemma zpos : 0<z0 := by unfold z0;positivity
lemma zdir : direction (z0 • zunit)=zunit := by
  have hne : z0 • zunit≠0 := by
    have h : ‖z0 • zunit‖=z0 := by simp [norm_smul,north_unit,abs_of_pos zpos]
    exact norm_ne_zero_iff.mp (h.trans_ne zpos.ne')
  rw [direction,if_neg hne,norm_smul,north_unit,mul_one,Real.norm_eq_abs,abs_of_pos zpos,smul_smul,inv_mul_cancel₀ zpos.ne',one_smul]

lemma mean_ring0 {X : Points 8} : (∑ j : Fin 4, ringShift X 0 j) = (4:ℝ) • mean (ringShift X 0) := by
  unfold mean;rw [smul_smul];norm_num [Fin.sum_univ_four]
lemma opp_mean {X : Points 8} (hc : Centered X) : mean (ringShift X 1) = -mean (ringShift X 0) := by
  have e : (X 4+X 5+X 6+X 7) = -(X 0+X 1+X 2+X 3) := by
    apply eq_neg_of_add_eq_zero_left
    change (∑ i,X i)=0 at hc
    rw [Fin.sum_univ_eight] at hc
    linear_combination (norm := abel) hc
  change (1/4:ℝ) • (X 4+X 5+X 6+X 7) = -((1/4:ℝ) • (X 0+X 1+X 2+X 3))
  rw [e,smul_neg]

def oriented (X : Points 8) : Points 8 := fun i => fixAxis (direction (mean (ringShift X 0))) (X i)

lemma oriented_copy (X : Points 8) : oriented X ∈ Copies X :=
  ⟨fixAxis (direction (mean (ringShift X 0))),Equiv.refl _,fun _ => rfl⟩

lemma oriented_mean (X : Points 8) :
    mean (ringShift (oriented X) 0) = ‖mean (ringShift X 0)‖ • zunit := by
  let m := mean (ringShift X 0)
  let Q := fixAxis (direction m)
  have e : mean (ringShift (oriented X) 0) = Q m := by
    simp [oriented,mean,ringShift,m,Q,map_add,map_smul]
  rw [e]
  have a := congrArg Q (scalar_direction m)
  change Q (‖m‖ • direction m) = Q m at a
  rw [map_smul,fixAxis_align _ (direction_unit m)] at a
  exact a.symm

lemma oriented_lim {X : ℕ → Points 8} {θ : ℝ} (hl : Tendsto X atTop (𝓝 (sqmodel θ))) :
    Tendsto (fun n => oriented (X n)) atTop (𝓝 (sqmodel θ)) := by
  have h := mean_cont.continuousAt.tendsto.comp ((rc_cont 0).continuousAt.tendsto.comp hl)
  rw [top_mean] at h
  have hne : z0 • zunit≠0 := by
    rw [←norm_ne_zero_iff,norm_smul,north_unit,Real.norm_eq_abs,abs_of_pos zpos,mul_one];exact zpos.ne'
  have ha := dir_lim h hne
  rw [zdir] at ha
  apply tendsto_pi_nhds.mpr;intro i
  exact fixAxis_lim ha ((continuous_apply i).continuousAt.tendsto.comp hl)

end Sphere.Work.M571
