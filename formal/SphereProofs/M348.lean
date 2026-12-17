import SphereTasks.Part1A
import SphereTasks.Part3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

noncomputable section
open scoped RealInnerProductSpace
open Set
namespace Sphere.Proofs
open Sphere.Tasks

namespace M348Aux

variable {X : Points 8} {h r c s : ℝ} {z p q x u : E}

def row (r : ℝ) (z p q : E) : Set E :=
  {z + r • p,z - r • p,z + r • q,z - r • q}

lemma mem_row : x ∈ row r z p q ↔
    x = z + r • p ∨ x = z - r • p ∨ x = z + r • q ∨ x = z - r • q := by
  simp [row]

def A (c s : ℝ) (p q : E) := c • p + s • q
def B (c s : ℝ) (p q : E) := (-s) • p + c • q

structure Pair (X : Points 8) (h r c s : ℝ) (z p q : E) : Prop where
  pp : ⟪p,p⟫ = 1
  qq : ⟪q,q⟫ = 1
  zz : ⟪z,z⟫ = h
  pq : ⟪p,q⟫ = 0
  zp : ⟪z,p⟫ = 0
  zq : ⟪z,q⟫ = 0
  span : ∀ u : E, ⟪z,u⟫ = 0 → ⟪p,u⟫ = 0 → ⟪q,u⟫ = 0 → u = 0
  cover : range X = row r z p q ∪ row r (-z) (A c s p q) (B c s p q)
  sep : ∀ x ∈ row r z p q, ∀ y ∈ row r (-z) (A c s p q) (B c s p q), ⟪x,y⟫ < h

lemma row_spin (r : ℝ) (z p q : E) : row r z q (-p) = row r z p q := by
  ext x
  rw [mem_row,mem_row,smul_neg,← sub_eq_add_neg,sub_neg_eq_add]
  tauto

lemma row_flip (r : ℝ) (z p q : E) : row r z p (-q) = row r z p q := by
  ext x
  rw [mem_row,mem_row,smul_neg,← sub_eq_add_neg,sub_neg_eq_add]
  tauto

namespace Pair
variable (d : Pair X h r c s z p q)
include d

lemma qp : ⟪q,p⟫ = 0 := by rw [real_inner_comm,d.pq]
lemma pz : ⟪p,z⟫ = 0 := by rw [real_inner_comm,d.zp]
lemma qz : ⟪q,z⟫ = 0 := by rw [real_inner_comm,d.zq]

lemma spin : Pair X h r c s z q (-p) := by
  have hA : A c s q (-p) = B c s p q := by unfold A B; module
  have hB : B c s q (-p) = -A c s p q := by unfold A B; module
  refine ⟨d.qq,by rw [inner_neg_neg,d.pp],d.zz,by rw [inner_neg_right,d.qp,neg_zero],
    d.zq,by rw [inner_neg_right,d.zp,neg_zero],?_,?_,?_⟩
  · intro u hz hq hp
    exact d.span u hz (by simpa using hp) hq
  · rw [hA,hB,row_spin,row_spin,d.cover]
  · rw [hA,hB,row_spin,row_spin]
    exact d.sep

lemma exchange (hc : c^2 + s^2 = 1) :
    Pair X h r c s (-z) (A c s p q) (-B c s p q) := by
  have he : A c s (A c s p q) (-B c s p q) = p := by
    calc
      _ = (c^2 + s^2) • p := by unfold A B; module
      _ = p := by rw [hc,one_smul]
  have hf : B c s (A c s p q) (-B c s p q) = -q := by
    calc
      _ = (c^2 + s^2) • (-q) := by unfold A B; module
      _ = -q := by rw [hc,one_smul]
  refine ⟨?_,?_,by rw [inner_neg_neg,d.zz],?_,?_,?_,?_,?_,?_⟩
  · simp only [A,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      d.pp,d.qq,d.pq,d.qp]
    linarith
  · simp only [inner_neg_neg,B,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,d.pp,d.qq,d.pq,d.qp]
    linarith
  · simp only [A,B,inner_neg_right,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,d.pp,d.qq,d.pq,d.qp]
    ring
  · simp [A,inner_add_right,real_inner_smul_right,d.zp,d.zq]
  · simp [B,inner_add_right,real_inner_smul_right,d.zp,d.zq]
  · intro u hz ha hb
    apply d.span u (by simpa using hz)
    · rw [← he,A,inner_add_left,real_inner_smul_left,real_inner_smul_left,ha,hb]
      ring
    · have hy : ⟪-q,u⟫ = 0 := by
        rw [← hf,B,inner_add_left,real_inner_smul_left,real_inner_smul_left,ha,hb]
        ring
      simpa using hy
  · rw [he,hf,neg_neg,row_flip,row_flip,union_comm,d.cover]
  · rw [he,hf,neg_neg,row_flip,row_flip]
    intro x hx y hy
    rw [real_inner_comm]
    exact d.sep _ hy _ hx

end Pair

lemma reflection_axis (hu : ‖u‖ = 1) (x : E) :
    ⟪reflection u x,u⟫ = -⟪x,u⟫ := by
  rw [reflection,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  ring

lemma reflection_inv (hu : ‖u‖ = 1) : Function.Involutive (reflection u) := by
  intro x
  rw [reflection,reflection_axis hu,reflection,mul_neg,neg_smul,sub_neg_eq_add,sub_add_cancel]

lemma reflection_inner (hu : ‖u‖ = 1) (x y : E) :
    ⟪reflection u x,reflection u y⟫ = ⟪x,y⟫ := by
  simp only [reflection,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hu,real_inner_comm y u]
  ring

lemma fixed_iff (hu : ‖u‖ = 1) (x : E) : reflection u x = x ↔ ⟪x,u⟫ = 0 := by
  constructor
  · intro h
    have e := reflection_axis hu x
    rw [h] at e
    linarith
  · intro h
    rw [reflection,h,mul_zero,zero_smul,sub_zero]

lemma unit_of_dot (x : E) (hx : ⟪x,x⟫ = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at hx
  nlinarith [norm_nonneg x]

lemma next_mem (hm : Mirror X u) (hx : x ∈ range X) : reflection u x ∈ range X := by
  rw [← hm.2]
  exact ⟨x,hx,rfl⟩

namespace Pair

variable (d : Pair X h r c s z p q)
include d

lemma near (hr : 0 < r) (hm : Mirror X u) (ha : reflection u (z + r • p) = z + r • p)
    (hx : x ∈ row r z p q) (he : ⟪z + r • p,x⟫ = h) :
    reflection u x = z + r • q ∨ reflection u x = z - r • q := by
  have hy := next_mem hm (d.cover.symm ▸ (Or.inl hx) : x ∈ range X)
  have hs := reflection_inner hm.1 (z + r • p) x
  rw [ha,he] at hs
  rw [d.cover] at hy
  rcases hy with hy|hy
  · rcases mem_row.mp hy with e|e|e|e
    · rw [e] at hs
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        d.zp,d.pz,d.zz,d.pp] at hs
      nlinarith
    · rw [e] at hs
      simp only [inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        d.zp,d.pz,d.zz,d.pp] at hs
      nlinarith
    · exact Or.inl e
    · exact Or.inr e
  · exact False.elim ((d.sep _ (mem_row.mpr (Or.inl rfl)) _ hy).ne hs)

lemma axis (hr : 0 < r) (hm : Mirror X u)
    (ha : reflection u (z + r • p) = z + r • p) : u = q ∨ u = -q := by
  have h1 : ⟪z + r • p,z + r • q⟫ = h := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      d.pz,d.zq,d.zz,d.pq]
    ring
  have h2 : ⟪z + r • p,z - r • q⟫ = h := by
    simp only [inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      d.pz,d.zq,d.zz,d.pq]
    ring
  have hs : reflection u (z + r • q) = z - r • q := by
    rcases d.near hr hm ha (mem_row.mpr (Or.inr (Or.inr (Or.inl rfl)))) h1 with e|e
    · rcases d.near hr hm ha (mem_row.mpr (Or.inr (Or.inr (Or.inr rfl)))) h2 with f|f
      · exact e.trans ((reflection_inv hm.1).injective (f.trans e.symm)).symm
      · rw [fixed_iff hm.1,inner_add_left,real_inner_smul_left] at e ha
        rw [fixed_iff hm.1,inner_sub_left,real_inner_smul_left] at f
        have hz : ⟪z,u⟫ = 0 := by linarith
        have hp : ⟪p,u⟫ = 0 := (mul_eq_zero.mp (by linarith : r*⟪p,u⟫ = 0)).resolve_left hr.ne'
        have hq : ⟪q,u⟫ = 0 := (mul_eq_zero.mp (by linarith : r*⟪q,u⟫ = 0)).resolve_left hr.ne'
        have hu := hm.1
        rw [d.span _ hz hp hq,norm_zero] at hu
        exact (zero_ne_one hu).elim
    · exact e
  let a := ⟪z + r • q,u⟫
  have he : a • u = r • q := by
    have ht := sub_eq_iff_eq_add.mp hs
    change z + r • q = z - r • q + (2*a) • u at ht
    have he : (2:ℝ) • (a • u) = (2:ℝ) • (r • q) := by
      rw [smul_smul,eq_sub_iff_add_eq'.mpr ht.symm]
      module
    exact (smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)) he
  have he' := congrArg norm he
  rw [norm_smul,norm_smul,hm.1,unit_of_dot _ d.qq,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hr,mul_one,mul_one] at he'
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at he'
    rw [he'] at he
    exact Or.inl (smul_right_injective E hr.ne' he)
  · rw [abs_of_nonpos h] at he'
    right
    apply smul_right_injective E hr.ne'
    change r • u = r • (-q)
    rw [smul_neg,← he,← he',neg_smul]

lemma pin (hh : 0 < h) (hr : 0 < r) (hc : 0 < c) (hs : 0 < s)
    (hm : Mirror X q) : c = s := by
  let a := -z + r • A c s p q
  have ha : a ∈ range X := by
    rw [d.cover]
    exact Or.inr (mem_row.mpr (Or.inl rfl))
  have hy := next_mem hm ha
  have e : reflection q a = -z + r • (c • p - s • q) := by
    unfold a A
    rw [reflection,inner_add_left,inner_neg_left,d.zq,real_inner_smul_left,
      inner_add_left,real_inner_smul_left,real_inner_smul_left,d.pq,d.qq]
    module
  rw [d.cover,e] at hy
  rcases hy with hy|hy
  · have he : ⟪z,-z + r • (c • p - s • q)⟫ = h := by
      rcases mem_row.mp hy with ht|ht|ht|ht <;> rw [ht] <;>
        simp only [inner_add_right,inner_sub_right,real_inner_smul_right,d.zp,d.zq,d.zz] <;> ring
    rw [inner_add_right,inner_neg_right,d.zz,real_inner_smul_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,d.zp,d.zq] at he
    linarith
  · have hq : r*s > 0 := mul_pos hr hs
    have hp : r*c > 0 := mul_pos hr hc
    rcases mem_row.mp hy with ht|ht|ht|ht
    · have he := congrArg (fun x => ⟪x,q⟫) ht
      simp only [A,inner_add_left,inner_sub_left,real_inner_smul_left,d.pq,d.qq] at he
      linarith
    · have he := congrArg (fun x => ⟪x,p⟫) ht
      simp only [A,inner_add_left,inner_sub_left,real_inner_smul_left,d.qp,d.pp] at he
      linarith
    · have he := congrArg (fun x => ⟪x,p⟫) ht
      simp only [B,inner_add_left,inner_sub_left,real_inner_smul_left,d.qp,d.pp] at he
      linarith
    · have he := congrArg (fun x => ⟪x,p⟫) ht
      simp only [B,inner_add_left,inner_sub_left,real_inner_smul_left,d.qp,d.pp] at he
      apply mul_left_cancel₀ hr.ne'
      linarith

lemma fixed_set (hr : 0 < r) (hc : 0 < c) (hs : 0 < s) :
    fixed X q = {z + r • p,z - r • p} := by
  have hq := unit_of_dot q d.qq
  ext x
  change (x ∈ range X ∧ reflection q x = x) ↔ _
  rw [fixed_iff hq,d.cover,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hx,h⟩
    rcases hx with hx|hx
    · rcases mem_row.mp hx with hi|hi|hi|hi
      · exact Or.inl hi
      · exact Or.inr hi
      · rw [hi,inner_add_left,d.zq,real_inner_smul_left,d.qq] at h
        linarith
      · rw [hi,inner_sub_left,d.zq,real_inner_smul_left,d.qq] at h
        linarith
    · rcases mem_row.mp hx with hi|hi|hi|hi <;> rw [hi] at h <;>
        simp only [A,B,inner_add_left,inner_sub_left,inner_neg_left,real_inner_smul_left,
          d.zq,d.pq,d.qq] at h <;> linarith [mul_pos hr hs,mul_pos hr hc]
  · rintro (rfl|rfl)
    · refine ⟨Or.inl (mem_row.mpr (Or.inl rfl)),?_⟩
      rw [inner_add_left,d.zq,real_inner_smul_left,d.pq,mul_zero,add_zero]
    · refine ⟨Or.inl (mem_row.mpr (Or.inr (Or.inl rfl))),?_⟩
      rw [inner_sub_left,d.zq,real_inner_smul_left,d.pq,mul_zero,sub_zero]

lemma distinct (hr : 0 < r) : z + r • p ≠ z - r • p := by
  intro h
  have he := congrArg (fun x => ⟪x,p⟫) h
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,d.pp] at he
  linarith

lemma reflect (hcs : c = s) : Mirror X q := by
  have hq := unit_of_dot q d.qq
  have step (x : E) (hx : x ∈ range X) : reflection q x ∈ range X := by
    rw [d.cover] at hx ⊢
    rcases hx with hx|hx
    · left
      rw [mem_row] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl
      · exact Or.inl ((fixed_iff hq _).mpr (by
          rw [inner_add_left,d.zq,real_inner_smul_left,d.pq,mul_zero,add_zero]))
      · exact Or.inr (Or.inl ((fixed_iff hq _).mpr (by
          rw [inner_sub_left,d.zq,real_inner_smul_left,d.pq,mul_zero,sub_zero])))
      · refine Or.inr (Or.inr (Or.inr ?_))
        rw [reflection,inner_add_left,d.zq,real_inner_smul_left,d.qq]
        module
      · refine Or.inr (Or.inr (Or.inl ?_))
        rw [reflection,inner_sub_left,d.zq,real_inner_smul_left,d.qq]
        module
    · right
      rw [mem_row] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl
      · refine Or.inr (Or.inr (Or.inr ?_))
        simp only [reflection,A,B,inner_add_left,inner_neg_left,real_inner_smul_left,
          d.zq,d.pq,d.qq,hcs]
        module
      · refine Or.inr (Or.inr (Or.inl ?_))
        simp only [reflection,A,B,inner_sub_left,inner_add_left,inner_neg_left,
          real_inner_smul_left,d.zq,d.pq,d.qq,hcs]
        module
      · refine Or.inr (Or.inl ?_)
        simp only [reflection,A,B,inner_add_left,inner_neg_left,real_inner_smul_left,
          d.zq,d.pq,d.qq,hcs]
        module
      · left
        simp only [reflection,A,B,inner_sub_left,inner_add_left,inner_neg_left,
          real_inner_smul_left,d.zq,d.pq,d.qq,hcs]
        module
  exact ⟨hq,Set.Subset.antisymm (Set.image_subset_iff.mpr step)
    (fun x hx => ⟨_,step x hx,reflection_inv hq _⟩)⟩

end Pair

def Result (X : Points 8) (c s : ℝ) (u : E) :=
  c = s ∧ (fixed X u).ncard = 2 ∧ ∃ v, Perpendicular X u v ∧ (fixed X v).ncard = 2 ∧
    Disjoint (fixed X u) (fixed X v)

namespace Pair
variable (d : Pair X h r c s z p q)
include d

lemma base (hh : 0 < h) (hr : 0 < r) (hc : 0 < c) (hs : 0 < s)
    (hm : Mirror X u) (ha : reflection u (z + r • p) = z + r • p) : Result X c s u := by
  have hu := d.axis hr hm ha
  have he : reflection u = reflection q := by
    rcases hu with rfl|rfl
    · rfl
    · funext x
      rw [reflection,reflection,inner_neg_right]
      module
  have hq : Mirror X q := by
    refine ⟨unit_of_dot _ d.qq,?_⟩
    rw [← he]
    exact hm.2
  have eq := d.pin hh hr hc hs hq
  have hf : fixed X u = {z + r • p,z - r • p} := by
    rw [← d.fixed_set hr hc hs]
    unfold fixed
    rw [he]
  have hf' := d.spin.fixed_set hr hc hs
  refine ⟨eq,by rw [hf]; exact ncard_pair (d.distinct hr),-p,
    ⟨d.spin.reflect eq,?_⟩,by rw [hf']; exact ncard_pair (d.spin.distinct hr),?_⟩
  · rcases hu with rfl|rfl <;> simp [d.qp]
  · rw [hf,hf']
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h0 : ⟪x,q⟫ = 0 := by
      rcases mem_insert_iff.mp hx with hx|hx
      · rw [hx,inner_add_left,d.zq,real_inner_smul_left,d.pq,mul_zero,add_zero]
      · rw [mem_singleton_iff.mp hx,inner_sub_left,d.zq,real_inner_smul_left,d.pq,mul_zero,sub_zero]
    rcases mem_insert_iff.mp hy with hy|hy
    · rw [hy,inner_add_left,d.zq,real_inner_smul_left,d.qq] at h0
      linarith
    · rw [mem_singleton_iff.mp hy,inner_sub_left,d.zq,real_inner_smul_left,d.qq] at h0
      linarith

lemma upper (hh : 0 < h) (hr : 0 < r) (hc : 0 < c) (hs : 0 < s)
    (hm : Mirror X u) (hx : x ∈ row r z p q) (ha : reflection u x = x) :
    Result X c s u := by
  rcases mem_row.mp hx with rfl|rfl|rfl|rfl
  · exact d.base hh hr hc hs hm ha
  · exact d.spin.spin.base hh hr hc hs hm (by simpa [sub_eq_add_neg] using ha)
  · exact d.spin.base hh hr hc hs hm ha
  · exact d.spin.spin.spin.base hh hr hc hs hm (by simpa [sub_eq_add_neg] using ha)

lemma classify (hh : 0 < h) (hr : 0 < r) (hc : 0 < c) (hs : 0 < s)
    (hcs : c^2 + s^2 = 1) (hm : Mirror X u) (hf : (fixed X u).Nonempty) :
    Result X c s u := by
  obtain ⟨x,hx,ha⟩ := hf
  rw [d.cover] at hx
  rcases hx with hx|hx
  · exact d.upper hh hr hc hs hm hx ha
  · apply (d.exchange hcs).upper hh hr hc hs hm _ ha
    rwa [row_flip]

end Pair

def corner (r : ℝ) (z p q : E) : Fin 4 → E :=
  ![z + r • p,z + r • q,z - r • p,z - r • q]

lemma row_eq (r : ℝ) (z p q : E) : row r z p q = range (corner r z p q) := by
  ext x
  rw [mem_row]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))

def e₁ := xyz 1 0 0
def e₂ := xyz 0 1 0
def pole (t : ℝ) := xyz 0 0 t

lemma formula (Q : O) (t θ : ℝ) (i : Fin 4) :
    Q (polar t (i.val * (Real.pi/2) + θ)) =
      corner (Real.sqrt (1-t^2)) (Q (pole t))
        (A (Real.cos θ) (Real.sin θ) (Q e₁) (Q e₂))
        (B (Real.cos θ) (Real.sin θ) (Q e₁) (Q e₂)) i := by
  have h2 : (2:ℝ) * (Real.pi/2) = Real.pi := by ring
  have h3 : (3:ℝ) * (Real.pi/2) = Real.pi + Real.pi/2 := by ring
  fin_cases i <;> simp only [corner,A,B,← map_smul,← map_add,← map_sub] <;> apply congrArg Q <;>
    apply PiLp.ext <;> intro j <;> fin_cases j <;>
    norm_num [polar,e₁,e₂,pole,xyz,h2,h3,Real.cos_add,Real.sin_add]

lemma top (Q : O) (hh : 0 < h) (θ : ℝ) (i : Fin 4) :
    Q (squarePair h θ (Fin.castAdd 4 i)) =
      corner (Real.sqrt (1-h)) (Q (pole (Real.sqrt h))) (Q e₁) (Q e₂) i := by
  have he := formula Q (Real.sqrt h) 0 i
  simpa [squarePair,Fin.castAdd,i.isLt,A,B,Real.sq_sqrt hh.le] using he

lemma bot (Q : O) (hh : 0 < h) (θ : ℝ) (i : Fin 4) :
    Q (squarePair h θ (Fin.natAdd 4 i)) =
      corner (Real.sqrt (1-h)) (-(Q (pole (Real.sqrt h))))
        (A (Real.cos θ) (Real.sin θ) (Q e₁) (Q e₂))
        (B (Real.cos θ) (Real.sin θ) (Q e₁) (Q e₂)) i := by
  have he := formula Q (-Real.sqrt h) θ i
  have hp : pole (-Real.sqrt h) = -pole (Real.sqrt h) := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [pole,xyz]
  simpa [squarePair,Fin.natAdd,Real.sq_sqrt hh.le,hp] using he

lemma model {θ : ℝ} (hh : 0 < h) (hc : crossBelow h θ)
    (he : shape X = shape (squarePair h θ)) :
    ∃ z p q, Pair X h (Real.sqrt (1-h)) (Real.cos θ) (Real.sin θ) z p q := by
  obtain ⟨Q,σ,hQ⟩ := (shape_eq_iff _ _).mp he
  refine ⟨Q (pole (Real.sqrt h)),Q e₁,Q e₂,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Q.inner_map_map,PiLp.inner_apply]
    simp [e₁,xyz,Fin.sum_univ_three]
  · rw [Q.inner_map_map,PiLp.inner_apply]
    simp [e₂,xyz,Fin.sum_univ_three]
  · rw [Q.inner_map_map,PiLp.inner_apply]
    simpa [pole,xyz,Fin.sum_univ_three,pow_two] using Real.sq_sqrt hh.le
  · rw [Q.inner_map_map,PiLp.inner_apply]
    simp [e₁,e₂,xyz,Fin.sum_univ_three]
  · rw [Q.inner_map_map,PiLp.inner_apply]
    simp [pole,e₁,xyz,Fin.sum_univ_three]
  · rw [Q.inner_map_map,PiLp.inner_apply]
    simp [pole,e₂,xyz,Fin.sum_univ_three]
  · intro u hz hp hq
    obtain ⟨v,rfl⟩ := Q.surjective u
    simp only [Q.inner_map_map,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three] at hz hp hq
    simp [pole,e₁,e₂,xyz,(Real.sqrt_pos.mpr hh).ne'] at hz hp hq
    have hv : v = 0 := by
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hp
      · exact hq
      · exact hz
    rw [hv,map_zero]
  · rw [row_eq,row_eq]
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      rw [hQ]
      generalize σ j = i
      change Fin (4+4) at i
      cases i using Fin.addCases with
      | left i => exact Or.inl ⟨i,(top Q hh θ i).symm⟩
      | right i => exact Or.inr ⟨i,(bot Q hh θ i).symm⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨σ.symm (Fin.castAdd 4 i),by rw [hQ,σ.apply_symm_apply,top Q hh]⟩
      · exact ⟨σ.symm (Fin.natAdd 4 i),by rw [hQ,σ.apply_symm_apply,bot Q hh]⟩
  · rw [row_eq,row_eq]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [← top Q hh θ i,← bot Q hh θ j,Q.inner_map_map]
    exact hc _ _ i.isLt (Nat.le_add_right _ _)

end M348Aux
open M348Aux

theorem verifiedM348 (hM102 : M102) : M348 := by
  -- Work directly with the attained orthogonal match, including its labels.
  clear hM102
  intro X h θ u _ hh hh' ht ht' hc he hm hf
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  obtain ⟨z,p,q,d⟩ := model hh hc he
  obtain ⟨hcs,hfix,hv⟩ := d.classify hh (Real.sqrt_pos.mpr (by linarith)) hcos hs
    (Real.cos_sq_add_sin_sq θ) hm hf
  have heq : Real.pi/2 - θ = θ := Real.strictMonoOn_sin.injOn
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    ((Real.sin_pi_div_two_sub θ).trans hcs)
  exact ⟨by linarith,hfix,hv⟩

end Sphere.Proofs
