import SphereWork.M549.HalfSmooth

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Spectrum

def argU (height : Bool) (t : ℝ) := if height then t else 0
def argW (height : Bool) (t : ℝ) := if height then 0 else t
def probe (height : Bool) (f : ℝ → ℝ) (M : ℝ) := cfLine 2 f M (argU height) 0 (argW height)
def curve (height : Bool) (M t : ℝ) := inHalf M (argU height t) 0 (argW height t)

lemma probe_true (f : ℝ → ℝ) (M : ℝ) : probe true f M = heightCoef f M := rfl
lemma probe_false (f : ℝ → ℝ) (M : ℝ) : probe false f M = cfLine 2 f M 0 0 id := rfl

lemma reg_soft (s : ℝ) : ContDiff ℝ ∞ (softExp s) := by unfold softExp; fun_prop
lemma reg_atom (s : ℝ) : ContDiff ℝ ∞ (scaledAtom s) := by unfold scaledAtom; fun_prop
lemma reg_mix (p : ℝ) : ContDiff ℝ ∞ (criticalMix p) := by
  have a := reg_atom (1/10)
  have b := reg_atom 5
  have d := reg_atom 200
  unfold criticalMix
  fun_prop

lemma reg_curve (b : Bool) {M : ℝ} (h : 0 < M) (l : M < 1) :
    ContDiffAt ℝ ∞ (curve b M) 0 := by
  exact half_smooth (M := fun _ => M) (u := argU b) (v := fun _ => 0) (ψ := argW b)
    contDiffAt_const (by cases b <;> first | exact contDiffAt_const | exact contDiffAt_id) contDiffAt_const
    (by cases b <;> first | exact contDiffAt_const | exact contDiffAt_id) h l (by simp [argU]) rfl

lemma probe_affine (b : Bool) {M : ℝ} (h : 0 < M) (l : M < 1)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a c : ℝ) :
    probe b (fun t => c + (f t + a*g t)) M = probe b f M + a * probe b g M := by
  let Z := curve b M
  let F := fun t => Energy (dot f) (Z t)
  let G := fun t => Energy (dot g) (Z t)
  have cf : ContDiffAt ℝ 2 F 0 :=
    (family_energy (f := fun _ => f) (reg_curve b h l)
      (fun _ => hf.contDiffAt.comp _ contDiffAt_snd)).of_le (by norm_num)
  have cg : ContDiffAt ℝ 2 G 0 :=
    (family_energy (f := fun _ => g) (reg_curve b h l)
      (fun _ => hg.contDiffAt.comp _ contDiffAt_snd)).of_le (by norm_num)
  let k := Energy (dot (fun _ => c)) (Z 0)
  have eq : (fun t => Energy (dot (fun x => c + (f x + a*g x))) (Z t)) =
      fun t => k + (F t + a * G t) := by
    funext t
    simp only [F,G,k,Energy,dot,Finset.sum_add_distrib,Finset.mul_sum]
  change iteratedDeriv 2 (fun t => Energy (dot (fun x => c + (f x + a*g x))) (Z t)) 0 / _ =
    iteratedDeriv 2 F 0 / _ + a * (iteratedDeriv 2 G 0 / _)
  rw [eq,iteratedDeriv_const_add (by decide),iteratedDeriv_fun_add cf
    (contDiffAt_const.mul cg),iteratedDeriv_const_mul a cg]
  ring

lemma probe_add (b : Bool) {M : ℝ} (h : 0 < M) (l : M < 1)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    probe b (fun t => f t + a*g t) M = probe b f M + a * probe b g M := by
  simpa only [zero_add] using probe_affine b h l hf hg a 0

lemma probe_atom (b : Bool) (s : ℝ) :
    probe b (scaledAtom s) codeQ = Real.exp (-s*codeQ) * probe b (softExp s) codeQ := by
  let d := Real.exp (-s*codeQ)
  have e : scaledAtom s = fun t => d/s + ((0:ℝ) + d*softExp s t) := by
    funext t
    unfold d scaledAtom softExp
    rw [show s*(t-codeQ) = -s*codeQ+s*t by ring,Real.exp_add]
    ring
  have z : probe b (fun _ => 0) codeQ = 0 := by simp [probe,cfLine,Energy,dot]
  rw [e,probe_affine b q_pos q_lt_one contDiff_const (reg_soft s),z,zero_add]

def w5 (p : ℝ) := -(1-p)*heightCoef (scaledAtom (1/10)) codeQ/heightCoef (scaledAtom 5) codeQ
def w200 (p : ℝ) := -p*heightCoef (scaledAtom (1/10)) codeQ/heightCoef (scaledAtom 200) codeQ

lemma mix_rep (p : ℝ) : criticalMix p = fun t =>
    scaledAtom (1/10) t + w5 p * scaledAtom 5 t + w200 p * scaledAtom 200 t := by
  funext t
  unfold criticalMix w5 w200
  ring

lemma probe_mix (b : Bool) (p : ℝ) :
    probe b (criticalMix p) codeQ = probe b (scaledAtom (1/10)) codeQ +
      w5 p * probe b (scaledAtom 5) codeQ + w200 p * probe b (scaledAtom 200) codeQ := by
  have a := reg_atom (1/10)
  have k := reg_atom 5
  rw [mix_rep,probe_add b q_pos q_lt_one (a.add (contDiff_const.mul k)) (reg_atom 200),
    probe_add b q_pos q_lt_one a k]


lemma t_pos (h : M536) : 0 < eightT2 := by linarith [h.2.2.1]

lemma height_zero (h : M536) : heightCoef (softExp eightT2) codeQ = 0 := by
  have e := (h.2.2.2.2.2.2 eightT2 (t_pos h)).2.2.2.mpr rfl
  unfold eightAlpha at e
  have q := q_pos
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right q.ne')).resolve_left (by norm_num)

lemma height_small (h : M536) : heightCoef (scaledAtom (1/10)) codeQ < 0 := by
  have e := (h.2.2.2.2.2.2 (1/10) (by norm_num)).2.2.1.mpr (by linarith [h.2.2.1])
  rw [← probe_true,probe_atom,probe_true]
  apply mul_neg_of_pos_of_neg (Real.exp_pos _)
  unfold eightAlpha at e
  have q := q_pos
  have a := (div_lt_iff₀ q).mp e
  linarith

lemma height_large (h : M536) {s : ℝ} (hs : 5 ≤ s) : 0 < heightCoef (scaledAtom s) codeQ := by
  have u : eightT2 < s := by linarith [h.2.2.2.1]
  have a := (h.2.2.2.2.2.2 s (by linarith)).2.2
  have e : 0 < eightAlpha s := lt_of_le_of_ne (not_lt.mp (mt a.1.mp (not_lt.mpr u.le)))
    (Ne.symm (mt a.2.mp u.ne'))
  rw [← probe_true,probe_atom,probe_true]
  apply mul_pos (Real.exp_pos _)
  unfold eightAlpha at e
  have b := (div_pos_iff_of_pos_right q_pos).mp e
  linarith

lemma weight_pos (h : M536) {p : ℝ} (hp : 0 < p) (lp : p < 1) : 0 < w5 p ∧ 0 < w200 p :=
  ⟨div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (sub_pos.mpr lp)) (height_small h))
    (height_large h le_rfl),
   div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hp) (height_small h))
    (height_large h (by norm_num))⟩

lemma atom_twist (h : M535) {s : ℝ} (hs : 0 < s) : 0 < probe false (scaledAtom s) codeQ := by
  rw [probe_atom,probe_false]
  apply mul_pos (Real.exp_pos _)
  have t := (h s hs).2.1
  unfold eightGamma at t
  linarith

lemma mix_twist (h : M535) (g : M536) {p : ℝ} (hp : 0 < p) (lp : p < 1) :
    0 < cfLine 2 (criticalMix p) codeQ 0 0 id := by
  rw [← probe_false,probe_mix]
  obtain ⟨a,b⟩ := weight_pos g hp lp
  exact add_pos (add_pos (atom_twist h (by norm_num)) (mul_pos a (atom_twist h (by norm_num))))
    (mul_pos b (atom_twist h (by norm_num)))

lemma pure_spec {s : ℝ} (hs : 0 < s) : FiniteSpectrum (softExp s) 1 := by
  refine ⟨by decide,fun _ => 1/s,fun _ => s,-1/s,fun _ => ⟨by positivity,hs⟩,?_⟩
  intro t _
  simp [softExp,expPot]
  ring

lemma shifted_mix_spec {p a : ℝ} (h₁ : 0 < w5 p + a) (h₂ : 0 < w200 p) :
    FiniteSpectrum (fun t => criticalMix p t + a * scaledAtom 5 t) 3 := by
  let lam : Fin 3 → ℝ := ![1/10,5,200]
  let w : Fin 3 → ℝ := ![1,w5 p + a,w200 p]
  have hw (i) : 0 < w i := by fin_cases i <;> simp [w,h₁,h₂]
  have hl (i) : 0 < lam i := by fin_cases i <;> norm_num [lam]
  refine ⟨by decide,fun i => w i * Real.exp (-lam i*codeQ) / lam i,lam,0,
    fun i => ⟨div_pos (mul_pos (hw i) (Real.exp_pos _)) (hl i),hl i⟩,?_⟩
  intro t _
  have e (s : ℝ) : scaledAtom s t = Real.exp (-s*codeQ) / s * expPot s t := by
    unfold scaledAtom expPot
    rw [show s*(t-codeQ) = -s*codeQ+s*t by ring,Real.exp_add]
    ring
  rw [mix_rep,Fin.sum_univ_three]
  simp [e,w,lam]
  ring

end Spectrum

end Sphere.Proofs.M549Work
