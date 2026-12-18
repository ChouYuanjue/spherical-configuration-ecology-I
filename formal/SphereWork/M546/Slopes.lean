import SphereWork.M546.Reflect

namespace Sphere.Work.M546

open Sphere.Tasks Sphere.Work.M546.Reused Filter Topology
noncomputable section

def qBox : IV := Expr.value qE (ivRat 0 1) (ivRat 0 1)
def tBox : IV :=
  (idivDn (24421840*S_val) 10000000,idivUp (24421842*S_val) 10000000)

def capE : Expr := heightE Expr.m Expr.s
def expE : Expr := heightE Expr.s Expr.m
def slopeCap : IV := Expr.diff capE qBox tBox
def slopeExp : IV := Expr.diff expE tBox qBox
def shiftBox : IV := ivMul (ivNeg slopeCap) (ivRecip slopeExp)

lemma q_mem : InIV qBox codeQ := by
  have h : InIV (ivRat 0 1) (0 : ℝ) := by
    simpa using (inIV_ivRat (p:=0) (q:=1) (by decide))
  obtain ⟨_,_,hv,_⟩ := Expr.sound qE h h (by decide +kernel)
  rw [eval_qE] at hv
  exact hv

lemma t_mem (h : M536) : InIV tBox eightT2 := by
  unfold M536 at h
  have ha := h.2.2.1.le
  have hb := h.2.2.2.1.le
  rw [show (2.4421840 : ℝ) = ((24421840 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) by norm_num] at ha
  rw [show (2.4421842 : ℝ) = ((24421842 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) by norm_num] at hb
  exact inIV_bounds (by decide : 0 < (10000000:ℕ)) ha hb

lemma t_pos (h : M536) : 0 < eightT2 := by
  unfold M536 at h
  linarith only [h.2.2.1]

private lemma zeroBulk (h : M536) : heightBulk codeQ eightT2 = 0 := by
  have hs := t_pos h
  unfold M536 at h
  have hh := ((h.2.2.2.2.2.2 eightT2 hs).2.2.2).2 rfl
  unfold eightAlpha at hh
  rw [height_generic codeQ eightT2 codeQ_pos_C codeQ_lt_one_C hs.ne'] at hh
  have hz := (div_eq_zero_iff.mp hh).resolve_right codeQ_pos_C.ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left
    (Real.exp_ne_zero _)

private lemma dFactor (s : ℝ) : HasDerivAt factor (codeQ*factor s) s :=
  ((hasDerivAt_id s).mul_const codeQ).exp.congr_deriv (by simp [factor, id_eq, mul_comm])

lemma slopes (h : M536) (hC : Expr.good capE qBox tBox = true)
    (hS : Expr.good expE tBox qBox = true) :
    ∃ a b : ℝ, InIV slopeCap a ∧ InIV slopeExp b ∧
      deriv (heightCoef (softExp eightT2)) codeQ = factor eightT2*a ∧
      deriv (fun s => heightCoef (softExp s) codeQ) eightT2 = factor eightT2*b := by
  have hs := t_pos h
  obtain ⟨a,ha,_,haB⟩ := Expr.sound capE q_mem (t_mem h) hC
  obtain ⟨b,hb,_,hbB⟩ := Expr.sound expE (t_mem h) q_mem hS
  have ha' : HasDerivAt (fun m => heightBulk m eightT2) a codeQ := by
    simpa only [capE,eval_heightE,Expr.eval] using ha
  have hb' : HasDerivAt (fun s => heightBulk codeQ s) b eightT2 := by
    simpa only [expE,eval_heightE,Expr.eval] using hb
  have hma : (heightCoef (softExp eightT2)) =ᶠ[𝓝 codeQ]
      (fun m => factor eightT2*heightBulk m eightT2) := by
    filter_upwards [Ioo_mem_nhds codeQ_pos_C codeQ_lt_one_C] with m hm
    exact height_generic m eightT2 hm.1 hm.2 hs.ne'
  have hsb : (fun s => heightCoef (softExp s) codeQ) =ᶠ[𝓝 eightT2]
      (fun s => factor s*heightBulk codeQ s) := by
    filter_upwards [Ioi_mem_nhds hs] with s hS
    exact height_generic codeQ s codeQ_pos_C codeQ_lt_one_C (ne_of_gt hS)
  have hb'' : HasDerivAt (fun s => factor s*heightBulk codeQ s) (factor eightT2*b) eightT2 :=
    ((dFactor eightT2).fun_mul hb').congr_deriv (by rw [zeroBulk h]; ring)
  exact ⟨a,b,haB,hbB,((ha'.const_mul (factor eightT2)).congr_of_eventuallyEq hma).deriv,
    (hb''.congr_of_eventuallyEq hsb).deriv⟩

end
end Sphere.Work.M546
