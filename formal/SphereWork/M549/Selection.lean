import SphereWork.M549.Pattern
import SphereWork.M549.Anti
import SphereWork.M549.TypeLM
import SphereWork.M549.TypeR

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Family
variable {ℓ : ℝ} {P : Family ℓ}

lemma type_pattern (h : P.strict) {δ : ℝ} (d : 0 < δ)
    (anti : HasType (inHalf (cap δ) 0 0 0) D4d [8]) {z : Coord}
    (g : nearBase (params δ z)) (k : P.Pattern z) :
    phaseType (shapeAt δ z) (phasePoint ℓ P.a P.b) := by
  obtain ⟨_,_,le,_⟩ := P.phase h
  have m : 0 < cap δ := add_pos q_pos d
  have s := Real.sqrt_pos.mpr m
  have r := rad_pos d
  have u {x y : ℝ} (e : x < y) : Real.sqrt (cap δ) * Real.exp x < Real.sqrt (cap δ) * Real.exp y :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr e) s
  let Y := shapeAt δ z
  change (if P.p = 0 then HasType Y D4d [8] else if P.q = 0 then HasType Y D2 [4,4]
    else if P.p = P.q then HasType Y C2v [4,2,2] else HasType Y C2 [2,2,2,2])
  by_cases w : P.p = 0
  · have v : P.q = 0 := by linarith [(P.phase h).second.lo]
    obtain ⟨a,b⟩ := k.diagonal (w.trans v.symm)
    have e : Y = inHalf (cap δ) 0 0 0 := by simp [Y,shapeAt,uh,vh,a,b,k.axis v]
    rw [ite_eq_left w,e]
    exact anti
  rw [ite_eq_right w]
  have e : Y = ring8 (hA (params δ z)) (hB (params δ z)) (hH (params δ z))
      (hE (params δ z)) (hC (params δ z)) (hS (params δ z)) := inHalf_hgt (params δ z)
  rw [e]
  by_cases v : P.q = 0
  · have z0 := k.axis v
    have a : 0 < z.1 := by linarith [k.gap (lt_of_le_of_ne le (fun t => w (t.symm.trans v)))]
    have t : 0 < radius δ*uh z := mul_pos r (by unfold uh; linarith)
    have i : vh z = uh z := by simp [vh,uh,z0]
    rw [ite_eq_left v]
    simp only [nearBase,hA,hB,hH,hE,params,stretch,i] at g ⊢
    exact type_right g (u (by linarith))
  rw [ite_eq_right v]
  have hy := k.above (lt_of_le_of_ne (P.phase h).second.lo (Ne.symm v))
  by_cases e : P.p = P.q
  · obtain ⟨a,b⟩ := k.diagonal e
    have t : 0 < radius δ*uh z := mul_pos r (by unfold uh; linarith)
    have i : vh z = 0 := by simp [vh,a]
    rw [ite_eq_left e]
    simp only [nearBase,hA,hB,hH,hE,hC,hS,params,stretch,i,b,mul_zero,neg_zero,
      add_zero,Real.cos_pi_div_four,Real.sin_pi_div_four] at g ⊢
    exact type_left g (u (by linarith)) (u (by linarith))
  rw [ite_eq_right e]
  have a := k.gap (lt_of_le_of_ne le (Ne.symm e))
  have i : radius δ*vh z < radius δ*uh z := mul_lt_mul_of_pos_left
    (by unfold uh vh; linarith) r
  have j : 0 < radius δ*vh z := mul_pos r (by unfold vh; linarith)
  apply type_mid g
  · exact u i
  · exact u (neg_lt_self j)
  · exact u (neg_lt_neg i)

namespace Chart
variable (C : P.Chart)

theorem select (h519 : M519) (h534 : M534) (h535 : M535) (h548 : M548) (h : P.strict)
    {A : ℝ → Coord → Prop} (e : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), A p.1 p.2) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ y, A δ y ∧ C.minAt δ y ∧ C.Critical δ y ∧
      (∀ X, capMin (P.g δ) (cap δ) X → shape X = shape (C.view δ y)) ∧
      phaseType (C.view δ y) (phasePoint ℓ P.a P.b) := by
  obtain ⟨r,hr,u⟩ := C.unique_raw h
  let J := fun δ z => dist z P.center < r ∧ nearBase (params δ z) ∧
    (P.uniqueIn δ r → P.wins δ z → P.Pattern z) ∧
    C.inv δ (P.rect δ z) = z ∧ A δ (P.rect δ z) ∧
    (0 < δ → C.minAt δ (P.rect δ z) → C.Critical δ (P.rect δ z))
  have b : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), J p.1 p.2 := by
    have snd := continuous_snd.tendsto ((0:ℝ),P.center)
    filter_upwards [snd (Metric.ball_mem_nhds P.center hr),params_good P.center,
      snd.eventually (P.pattern_near h hr),C.left,P.rect_tendsto.eventually e,
      P.rect_tendsto.eventually (C.critical_near h)] with p d g k l a c
    exact ⟨d,g,k p.1,l,a,c⟩
  filter_upwards [P.repr_near h519 h534 h535 h548 h (E := J) b,u,
    (type_anti h534).filter_mono nhdsWithin_le_nhds,P.bound_and_existence,self_mem_nhdsWithin]
    with δ all uniq anti hex hd
  obtain ⟨X,hX⟩ := hex.1
  obtain ⟨z,sh,_,d,g,k,l,a,c⟩ := all X hX
  have w : P.wins δ z := capMin_shape hX sh
  have m : C.minAt δ (P.rect δ z) := by rwa [minAt,l]
  refine ⟨P.rect δ z,a,m,c hd m,?_,?_⟩
  · intro Y hY
    obtain ⟨v,eq,_,dv,-⟩ := all Y hY
    have vz := uniq v z dv d (capMin_shape hY eq) w
    rwa [view,l,← vz]
  · rw [view,l]
    exact type_pattern h hd anti g (k uniq w)

end Chart
end Family

end Sphere.Proofs.M549Work
