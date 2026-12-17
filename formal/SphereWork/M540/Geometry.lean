import SphereTasks.Part5
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Sphere.Work.M540

open Sphere Sphere.Tasks Set Filter Topology
open scoped BigOperators RealInnerProductSpace
noncomputable section

lemma q_pos : 0 < codeQ := by unfold codeQ; positivity

lemma q_lt_one : codeQ < 1 := by
  unfold codeQ
  rw [div_lt_iff₀ (by positivity : 0 < 1 + 2 * Real.sqrt 2)]
  have h : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  linarith

lemma q_poly : 7*codeQ^2 + 2*codeQ - 1 = 0 := by
  have hs : Real.sqrt (2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : 0 < 1 + 2 * Real.sqrt (2 : ℝ) := by positivity
  unfold codeQ
  field_simp [hd.ne']
  nlinarith only [hs]

def b (v : ℝ) : ℝ := Real.sqrt codeQ * Real.exp v
def e (v : ℝ) : ℝ := Real.sqrt codeQ * Real.exp (-v)
def k (v : ℝ) : ℝ := codeQ * (b v + e v) / (1 + codeQ)
def radicand (v : ℝ) : ℝ := k v ^ 2 + 1 - b v ^ 2 - e v ^ 2
def d (v : ℝ) : ℝ := Real.sqrt (radicand v) - k v
def a (v : ℝ) : ℝ := codeQ / d v
def radius (x : ℝ) : ℝ := Real.sqrt (1 - x^2)
def sc (v : ℝ) : ℝ := (codeQ+d v*b v)/(radius (d v)*radius (b v))
def cc (v : ℝ) : ℝ := (codeQ+d v*e v)/(radius (d v)*radius (e v))

lemma be (v : ℝ) : b v * e v = codeQ := by
  unfold b e
  calc
    _ = Real.sqrt codeQ ^ 2 * Real.exp (v + -v) := by rw [Real.exp_add]; ring
    _ = _ := by rw [add_neg_cancel, Real.exp_zero, mul_one, Real.sq_sqrt q_pos.le]

lemma hk (v : ℝ) : (1 + codeQ)*k v = codeQ*(b v+e v) := by
  unfold k
  have hh : 0 < 1 + codeQ := by linarith [q_pos]
  field_simp [hh.ne']

lemma b_zero : b 0 = Real.sqrt codeQ := by simp [b]
lemma e_zero : e 0 = Real.sqrt codeQ := by simp [e]

lemma core_zero : radicand 0 = (k 0 + Real.sqrt codeQ)^2 := by
  have hk0 := hk 0
  rw [b_zero,e_zero] at hk0
  have hs := Real.sq_sqrt q_pos.le
  have hp : 0 < 1 + codeQ := by linarith [q_pos]
  have hx : 2*k 0*Real.sqrt codeQ = 1-3*codeQ := by
    apply (mul_left_cancel₀ hp.ne')
    linear_combination 2 * Real.sqrt codeQ * hk0 + 4 * codeQ * hs + q_poly
  unfold radicand
  rw [b_zero,e_zero]
  nlinarith only [hx,hs]

lemma core_pos_zero : 0 < radicand 0 := by
  rw [core_zero]
  have h0 : 0 < Real.sqrt codeQ := Real.sqrt_pos.2 q_pos
  have h1 : 0 ≤ k 0 := by
    unfold k
    rw [b_zero, e_zero]
    exact div_nonneg (mul_nonneg q_pos.le (by positivity)) (by linarith [q_pos])
  exact sq_pos_of_pos (add_pos_of_nonneg_of_pos h1 h0)

lemma d_zero : d 0 = Real.sqrt codeQ := by
  unfold d
  rw [core_zero, Real.sqrt_sq]
  · ring
  · have h0 : 0 < Real.sqrt codeQ := Real.sqrt_pos.2 q_pos
    have h1 : 0 ≤ k 0 := by
      unfold k
      rw [b_zero, e_zero]
      exact div_nonneg (mul_nonneg q_pos.le (by positivity)) (by linarith [q_pos])
    positivity

lemma a_zero : a 0 = Real.sqrt codeQ := by
  unfold a
  rw [d_zero]
  have h0 : 0 < Real.sqrt codeQ := Real.sqrt_pos.2 q_pos
  apply (div_eq_iff h0.ne').2
  rw [← sq, Real.sq_sqrt q_pos.le]

lemma d_eq_curveD (v : ℝ) : d v = curveD codeQ v := rfl

lemma core_relation (v : ℝ) (hp : 0 ≤ radicand v) :
    d v^2 + 2*k v*d v + b v^2+e v^2 = 1 := by
  have hs := Real.sq_sqrt hp
  unfold radicand at hs
  unfold d radicand
  nlinarith only [hs]

lemma contB : ContinuousAt b 0 := by unfold b; fun_prop
lemma contE : ContinuousAt e 0 := by unfold e; fun_prop
lemma contK : ContinuousAt k 0 := by
  unfold k
  exact ((contB.add contE).const_mul codeQ).div_const _
lemma contCore : ContinuousAt radicand 0 := by
  unfold radicand
  exact (((contK.pow 2).add continuousAt_const).sub (contB.pow 2)).sub (contE.pow 2)
lemma contD : ContinuousAt d 0 := by
  unfold d
  exact (Real.continuous_sqrt.continuousAt.comp contCore).sub contK
lemma contA : ContinuousAt a 0 := by
  have hf : d 0 ≠ 0 := by rw [d_zero]; exact (Real.sqrt_pos.2 q_pos).ne'
  unfold a
  exact (continuousAt_const : ContinuousAt (fun _ : ℝ => codeQ) 0).div contD hf

structure Good (v : ℝ) : Prop where
  core : 0 < radicand v
  dpos : 0 < d v
  aa : 0 < 1 - a v^2
  bb : 0 < 1 - b v^2
  dd : 0 < 1 - d v^2
  ee : 0 < 1 - e v^2

lemma good_near : ∀ᶠ v in 𝓝 0, Good v := by
  have hq : 0 < 1 - Real.sqrt codeQ^2 := by
    rw [Real.sq_sqrt q_pos.le]
    exact sub_pos.2 q_lt_one
  have bounds (f : ℝ → ℝ) (hc : ContinuousAt f 0) (hf : f 0 = Real.sqrt codeQ) :
      ∀ᶠ v in 𝓝 0, 0 < 1 - f v^2 :=
    (continuousAt_const.sub (hc.pow 2)).eventually (isOpen_Ioi.mem_nhds (show 1-f 0^2 ∈ Ioi (0:ℝ) by change 0 < 1-f 0^2; simpa only [hf] using hq))
  filter_upwards [contCore.eventually (isOpen_Ioi.mem_nhds (show radicand 0 ∈ Ioi (0:ℝ) from core_pos_zero)),
    contD.eventually (isOpen_Ioi.mem_nhds (show d 0 ∈ Ioi (0:ℝ) by change 0 < d 0; rw [d_zero]; exact Real.sqrt_pos.2 q_pos)),
    bounds a contA a_zero, bounds b contB b_zero, bounds d contD d_zero, bounds e contE e_zero]
    with v hp hd ha hb hd' he
  exact ⟨hp, hd, ha, hb, hd', he⟩

lemma sin_cos_sq (v : ℝ) (h : Good v) : cc v^2 + sc v^2 = 1 := by
  have hdb := core_relation v h.core.le
  have hkk := hk v
  have hb := be v
  have rd : 0 < radius (d v) := Real.sqrt_pos.2 h.dd
  have re : 0 < radius (e v) := Real.sqrt_pos.2 h.ee
  have rb : 0 < radius (b v) := Real.sqrt_pos.2 h.bb
  have hd2 : radius (d v)^2 = 1-d v^2 := Real.sq_sqrt h.dd.le
  have he2 : radius (e v)^2 = 1-e v^2 := Real.sq_sqrt h.ee.le
  have hb2 : radius (b v)^2 = 1-b v^2 := Real.sq_sqrt h.bb.le
  have hC : (1+codeQ)*(1-d v^2-b v^2-e v^2)-2*d v*codeQ*(b v+e v) = 0 := by
    linear_combination -(1+codeQ)*hdb + 2*d v*hkk
  have hpoly :
      (1-d v^2)*(1-e v^2)*(1-b v^2) -
        (codeQ+d v*e v)^2*(1-b v^2) -
        (codeQ+d v*b v)^2*(1-e v^2) = 0 := by
    calc
      _ = (1-codeQ)*((1+codeQ)*(1-d v^2-b v^2-e v^2)-2*d v*codeQ*(b v+e v)) := by
        rw [← hb]
        ring
      _ = 0 := by rw [hC, mul_zero]
  simp only [cc, sc, div_pow, mul_pow, hd2, he2, hb2]
  have ht := (mul_pos (mul_pos h.dd h.ee) h.bb).ne'
  apply mul_right_cancel₀ ht
  calc
    _ = (codeQ+d v*e v)^2*(1-b v^2) + (codeQ+d v*b v)^2*(1-e v^2) := by
      field_simp [h.dd.ne',h.ee.ne',h.bb.ne']
      <;> ring
    _ = _ := by linarith only [hpoly]

lemma sat_angles (v : ℝ) (h : Good v) :
    Real.cos (Real.arccos (cc v)) = cc v ∧ Real.sin (Real.arccos (cc v)) = sc v := by
  have hsc : 0 < sc v := by
    unfold sc
    exact div_pos (add_pos_of_pos_of_nonneg q_pos (mul_nonneg h.dpos.le (by unfold b; positivity)))
      (mul_pos (Real.sqrt_pos.2 h.dd) (Real.sqrt_pos.2 h.bb))
  have he := sin_cos_sq v h
  have hle : cc v ≤ 1 := by
    by_contra! h'
    nlinarith only [he, sq_nonneg (sc v), sq_nonneg (cc v-1), h']
  have hge : -1 ≤ cc v := by
    by_contra! h'
    nlinarith only [he, sq_nonneg (sc v), sq_nonneg (cc v+1), h']
  refine ⟨Real.cos_arccos hge hle, ?_⟩
  rw [Real.sin_arccos, show 1-cc v^2 = sc v^2 by linarith only [he], Real.sqrt_sq hsc.le]

end
end Sphere.Work.M540
