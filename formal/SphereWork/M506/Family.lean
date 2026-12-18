import SphereWork.M506.Reach
import SphereWork.M506.Implicit
import SphereWork.M506.Finite

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n k m : ℕ} {X : Points n} {f g : ℝ → ℝ}

/-- The value supplied at a collision need not be the limit. Replace it by
the smooth exponential extension before optimizing on the closed space. -/
def Model (k : ℕ) (g : ℝ → ℝ) : Prop :=
  0 < k ∧ ∃ (a s : Fin k → ℝ) (c : ℝ),
    (∀ i, 0 < a i ∧ 0 < s i) ∧ ∀ t, g t = c + ∑ i, a i * expPot (s i) t

lemma extend (hf : FiniteSpectrum f k) :
    ∃ g, Model k g ∧ ∀ t < 1, f t = g t := by
  obtain ⟨hk,a,s,c,h,e⟩ := hf
  exact ⟨_,⟨hk,a,s,c,h,fun _ => rfl⟩,e⟩

lemma Model.finite (hf : Model k f) : FiniteSpectrum f k := by
  obtain ⟨hk,a,s,c,h,e⟩ := hf
  exact ⟨hk,a,s,c,h,fun t _ => e t⟩

lemma Model.smooth (hf : Model k f) : ContDiff ℝ 3 f := by
  obtain ⟨_,a,s,c,_,e⟩ := hf
  rw [funext e]
  unfold expPot
  fun_prop

lemma min_iff (h : ∀ t < 1, f t = g t) :
    Minimum (dot f) X ↔ Minimum (dot g) X :=
  ⟨minimum_congr_offset (c:=0) (fun t ht => by rw [zero_add,h t ht]),
   minimum_congr_offset (c:=0) (fun t ht => by rw [zero_add,h t ht])⟩

lemma nondeg (hc : Configuration X) (h : ∀ t < 1, f t = g t)
    (hf : Nondegenerate f X) : Nondegenerate g X := by
  intro v ht hr
  have he : secondVar f X v = secondVar g X v := by
    unfold secondVar
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hlt := inner_lt_one_of_config hc (Finset.mem_filter.mp hj).2
    have e : f =ᶠ[𝓝 ⟪X i,X j⟫] g := by
      filter_upwards [gt_mem_nhds hlt] with t ht using h t ht
    rw [e.iteratedDeriv_eq 2,e.deriv_eq]
  rw [← he]
  exact hf v ht hr

@[simp] lemma nodes_zero (f : ℝ → ℝ) : withNodes f (0:Vec m) = f := by
  funext t
  simp [withNodes]

theorem energy_smooth (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (fun z : Vec m × Points n => Energy (dot (withNodes f z.1)) z.2) := by
  unfold Energy dot withNodes expPot
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have hd (a : Fin n) : ContDiff ℝ 3 (fun z : Vec m × Points n => z.2 a) :=
    (ContinuousLinearMap.proj a : Points n →L[ℝ] E).contDiff.comp contDiff_snd
  have h := (hd i).inner ℝ (hd j)
  refine (hf.comp h).add (ContDiff.sum fun k _ => ?_)
  have hw : ContDiff ℝ 3 (fun z : Vec m × Points n => z.1 k) :=
    (ContinuousLinearMap.proj k : Vec m →L[ℝ] ℝ).contDiff.comp contDiff_fst
  exact hw.mul ((contDiff_const.mul h).exp)

theorem expand_energy (f : ℝ → ℝ) (w : Vec m) (Y : Points n) :
    Energy (dot (withNodes f w)) Y = Energy (dot f) Y +
      ∑ j, w j * Energy (dot (expPot (j.val+1 : ℝ))) Y := by
  simp only [Energy,dot,withNodes,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def family (f : ℝ → ℝ) (X : Points n) (m : ℕ) (z : Vec m × sectionSpace X) :=
  Energy (dot (withNodes f z.1)) (sliceMap X z.2)

lemma family_smooth (hf : ContDiff ℝ 3 f) (hc : Configuration X) :
    ContDiff ℝ 3 (family f X m) := by
  have a : ContDiff ℝ 3 (fun z : Vec m × sectionSpace X => (z.1,sliceMap X z.2)) :=
    contDiff_fst.prodMk ((slice_smooth hc).comp contDiff_snd)
  have h := (energy_smooth (m := m) (n := n) hf).comp a
  simp only [Function.comp_def] at h
  unfold family
  exact h

theorem critical (w : Vec m) (v : sectionSpace X)
    (hv : ∀ᶠ u in 𝓝 v, Configuration (sliceMap X u))
    (hmin : Minimum (dot (withNodes f w)) (sliceMap X v)) :
    grad (family f X m) (w,v) = 0 := by
  have h : IsLocalMin (fun u => family f X m (w,u)) v := by
    filter_upwards [hv] with u hu
    exact hmin.2 _ hu
  exact h.fderiv_eq_zero

end Sphere.Proofs.M506Work
