import SphereWork.M571.Absorb
import SphereWork.M571.Squares

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

def cross2 (k : Fin 2) (a b : E) := if k=0 then a 0*b 0 - a 1*b 1 else a 0*b 1+a 1*b 0
def pp (a b : E) := a 0*b 0+a 1*b 1
def shadow (k : Fin 2) (R : Points 4) := ∑ j, cross2 k (R j) (R j)

lemma inner_coord (a b : E) : ⟪a,b⟫ = pp a b+a 2*b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [pp,RCLike.inner_apply,conj_trivial];ring
lemma pp_norm (a : E) : pp a a = ‖a‖^2 - (a 2)^2 := by
  have h := inner_coord a a;rw [real_inner_self_eq_norm_sq] at h;linarith only [h,sq (a 2)]

lemma plane_det (k : Fin 2) (a b : E) :
    pp a a*(cross2 k a a+cross2 k b b) =
      (pp a a-pp b b)*cross2 k a a+2*pp a b*cross2 k a b := by
  fin_cases k <;> simp [pp,cross2] <;> ring

lemma shadow_components (k : Fin 2) (R : Points 4) :
    shadow k R = 4*cross2 k (mean R) (mean R) + 4*cross2 k (alt R) (alt R) +
      2*(cross2 k (diagA R) (diagA R)+cross2 k (diagB R) (diagB R)) := by
  fin_cases k <;> simp [shadow, cross2,alt,mean,diagA,diagB,Fin.sum_univ_four,
    PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

lemma meanZ (h : ℝ) : (h • zunit) 2 = h := by simp [zunit,xyz,PiLp.smul_apply]
lemma northPair (x : E) : ⟪x,zunit⟫ = x 2 := by
  rw [inner_coord];simp [pp,zunit,xyz]

lemma layer_shadow (k : Fin 2) {R : Points 4} {h : ℝ} (hm : mean R=h • zunit)
    (hu : ∀ j, ‖R j‖=1) :
    pp (diagA R) (diagA R)*shadow k R =
      4*pp (diagA R) (diagA R)*cross2 k (alt R) (alt R) +
      2*((-4*h*(alt R) 2 - ((diagA R) 2)^2+((diagB R) 2)^2) * cross2 k (diagA R) (diagA R) +
       2*(⟪diagA R,diagB R⟫-(diagA R) 2*(diagB R) 2)*cross2 k (diagA R) (diagB R)) := by
  have hdif := (ring_id R 0 hu).2.2.2.2.2
  rw [hm,real_inner_smul_left,real_inner_comm,northPair] at hdif
  have eq : pp (diagA R) (diagA R)-pp (diagB R) (diagB R) =
    -4*h*(alt R) 2 - ((diagA R) 2)^2+((diagB R) 2)^2 := by
    rw [pp_norm,pp_norm];linarith only [hdif,show -4*(h*(alt R) 2) = -4*h*(alt R) 2 by ring]
  have hid : pp (diagA R) (diagB R) = ⟪diagA R,diagB R⟫-(diagA R) 2*(diagB R) 2 := by
    rw [inner_coord];ring
  have hf := plane_det k (diagA R) (diagB R)
  rw [eq,hid] at hf
  rw [shadow_components,hm]
  have hv : cross2 k (h • zunit) (h • zunit)=0 := by simp [cross2,zunit,xyz,PiLp.smul_apply]
  rw [hv];linear_combination 2*hf

lemma full_shadow (k : Fin 2) (X : Points 8) :
    shadow k (ringShift X 0) + shadow k (ringShift X 1) =
      if k=0 then vFrame X 0 0-vFrame X 1 1 else 2*vFrame X 0 1 := by
  fin_cases k <;> simp [shadow,cross2,ringShift,vFrame,Fin.sum_univ_four,Fin.sum_univ_eight] <;> ring

lemma frame_entry_bound {X : Points 8} {q : ℝ} (a b : Fin 3) :
    |vFrame X a b-((if a=b then 4*(1-q) else 0)+(12*q-4)*zunit a*zunit b)| ≤
      Real.sqrt (refFrameError X zunit q) := by
  let f := fun i j : Fin 3 => (vFrame X i j-((if i=j then 4*(1-q) else 0)+(12*q-4)*zunit i*zunit j))^2
  have h1 := Finset.single_le_sum (f:=fun j => f a j) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have h2 := Finset.single_le_sum (f:=fun i => ∑ j,f i j) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have h := h1.trans h2
  change _^2 ≤ refFrameError X zunit q at h
  rw [←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

lemma shadow_bound {X : Points 8} {q : ℝ} (k : Fin 2) :
    |shadow k (ringShift X 0)+shadow k (ringShift X 1)| ≤ 2*Real.sqrt (refFrameError X zunit q) := by
  rw [full_shadow]
  fin_cases k
  · have a := frame_entry_bound (X:=X) (q:=q) 0 0
    have b := frame_entry_bound (X:=X) (q:=q) 1 1
    simp [zunit,xyz,abs_le] at a b ⊢
    exact ⟨by linarith only [a.1,b.2],by linarith only [a.2,b.1]⟩
  · have a := frame_entry_bound (X:=X) (q:=q) 0 1
    simp [zunit,xyz,abs_le] at a ⊢
    exact ⟨by linarith only [a.1],by linarith only [a.2]⟩
end Sphere.Work.M571
