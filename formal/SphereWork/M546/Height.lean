import SphereWork.M546.Pure

namespace Sphere.Work.M546

open Sphere Sphere.Tasks Sphere.Work.M546.Reused Filter Set Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def c45 : ℝ := Real.sqrt 2/2

def heightBulk (m s : ℝ) : ℝ :=
  let D := 2*m + m^2/(1-m)
  let H := fun c => 4*(-m - c*D+s*m^2*(1+c)^2) *
    Real.exp (s*(-m+c*(1-m)-codeQ))
  (8*m+16*s*m^2)*Real.exp (s*(2*m-1-codeQ)) + H c45 + H (-c45)

private def ray (m w t : ℝ) : ℝ := Real.sqrt m * Real.exp (w*t)

private def rayJ (m w : ℝ) : Jet4 (ray m w) :=
  (jetLin w).expJet.smul (Real.sqrt m)

private lemma ray_coeff (m w : ℝ) :
    (rayJ m w).c0 = Real.sqrt m ∧ (rayJ m w).c1 = w*Real.sqrt m ∧
    (rayJ m w).c2 = w^2*Real.sqrt m := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [rayJ, jetLin, Jet4.congr, Jet4.idJet, Jet4.expJet, Jet4.smul, mul_comm] <;> ring

private def sqRay (m w : ℝ) : Jet4 (fun t => 1 - ray m w t * ray m w t) :=
  (Jet4.const 1).sub ((rayJ m w).mul (rayJ m w))

private lemma sq_coeff (m w : ℝ) (hm : 0 < m) :
    (sqRay m w).c0 = 1-m ∧ (sqRay m w).c1 = -2*w*m ∧
      (sqRay m w).c2 = -4*w^2*m := by
  have hr := Real.sq_sqrt hm.le
  rcases ray_coeff m w with ⟨h0,h1,h2⟩
  simp only [sqRay,Jet4.sub,Jet4.mul,Jet4.const,h0,h1,h2]
  constructor
  · nlinarith only [hr]
  · constructor <;> ring_nf <;> simp only [hr] <;> ring

private def rtRay (m w : ℝ) (hm : 0 < m) (hm' : m < 1) :
    Jet4 (fun t => Real.sqrt (1-m)*Real.sqrt (1-ray m w t*ray m w t)) :=
  ((sqRay m w).sqrtJet (by rw [(sq_coeff m w hm).1]; exact sub_pos.2 hm')).smul
    (Real.sqrt (1-m))

private lemma rt_coeff (m w : ℝ) (hm : 0 < m) (hm' : m < 1) :
    (rtRay m w hm hm').c0 = 1-m ∧ (rtRay m w hm hm').c1 = -w*m ∧
      (rtRay m w hm hm').c2 = -(w^2)*(2*m+m^2/(1-m)) := by
  rcases sq_coeff m w hm with ⟨h0,h1,h2⟩
  have hp : 0 < 1-m := sub_pos.2 hm'
  have hR : 0 < Real.sqrt (1-m) := Real.sqrt_pos.2 hp
  have hsq : Real.sqrt (1-m)^2 = 1-m := Real.sq_sqrt hp.le
  simp only [rtRay,Jet4.smul,Jet4.sqrtJet,h0,h1,h2]
  constructor
  · nlinarith only [hsq]
  · constructor <;> field_simp [hp.ne',hR.ne'] <;> ring_nf <;>
      simp only [hsq] <;> ring

private def diagJ (m w : ℝ) : Jet4 (fun t => 2*(ray m w t*ray m w t)-1) :=
  (((rayJ m w).mul (rayJ m w)).smul 2).sub (Jet4.const 1)

private lemma diag_coeff (m w : ℝ) (hm : 0 < m) :
    (diagJ m w).c0 = 2*m-1 ∧ (diagJ m w).c1 = 4*w*m ∧ (diagJ m w).c2 = 8*w^2*m := by
  have hsq := Real.sq_sqrt hm.le
  rcases ray_coeff m w with ⟨h0,h1,h2⟩
  simp only [diagJ,Jet4.sub,Jet4.smul,Jet4.mul,Jet4.const,h0,h1,h2]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> simp only [hsq] <;> ring

private def crossJ (m w c : ℝ) (hm : 0 < m) (hm' : m < 1) :
    Jet4 (fun t => -Real.sqrt m*ray m w t+
      c*(Real.sqrt (1-m)*Real.sqrt (1-ray m w t*ray m w t))) :=
  ((rayJ m w).smul (-Real.sqrt m)).add ((rtRay m w hm hm').smul c)

private lemma cross_coeff (m w c : ℝ) (hm : 0 < m) (hm' : m < 1) :
    (crossJ m w c hm hm').c0 = -m+c*(1-m) ∧
      (crossJ m w c hm hm').c1 = -w*m*(1+c) ∧
      (crossJ m w c hm hm').c2 = -(w^2)*(m+c*(2*m+m^2/(1-m))) := by
  have hsq := Real.sq_sqrt hm.le
  rcases ray_coeff m w with ⟨h0,h1,h2⟩
  rcases rt_coeff m w hm hm' with ⟨j0,j1,j2⟩
  simp only [crossJ,Jet4.add,Jet4.smul,h0,h1,h2,j0,j1,j2]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> simp only [hsq] <;> ring

private lemma atom_c2 {f : ℝ → ℝ} (J : Jet4 f) (s : ℝ) (hs : s ≠ 0) :
    (scaledAtomJet s J).c2 = (J.c2+s*J.c1^2)*Real.exp (s*(J.c0-codeQ)) := by
  dsimp only [scaledAtomJet,Jet4.congr,Jet4.smul,Jet4.expJet,Jet4.sub,Jet4.const]
  field_simp [hs] <;> ring

private def constBlock (m s : ℝ) : ℝ := 8*scaledAtom s m+2*scaledAtom s (2*m-1)

private lemma group_match (m s : ℝ) (hm : 0 < m) (hm' : m < 1) :
    let U := fun t => scaledAtom s (2*(ray m 1 t*ray m 1 t)-1)
    let D := fun t => scaledAtom s (2*(ray m (-1) t*ray m (-1) t)-1)
    let T := fun w c t => scaledAtom s (-Real.sqrt m*ray m w t+
      c*(Real.sqrt (1-m)*Real.sqrt (1-ray m w t*ray m w t)))
    (fun t => Energy (dot (scaledAtom s)) (inHalf m t 0 0)) =ᶠ[𝓝 0]
      (fun t => ((U t+D t)+constBlock m s)+
        4*(T 1 c45 t+T (-1) c45 t+T 1 (-c45) t+T (-1) (-c45) t)) := by
  have h1 : ContinuousAt (fun t : ℝ => 1-m * Real.exp t ^ 2) 0 := by fun_prop
  have h2 : ContinuousAt (fun t : ℝ => 1-m * Real.exp (-t) ^ 2) 0 := by fun_prop
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ 1-m*Real.exp t^2 :=
    h1.eventually (Ici_mem_nhds (by simpa using hm'))
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ 1-m*Real.exp (-t)^2 :=
    h2.eventually (Ici_mem_nhds (by simpa using hm'))
  dsimp only
  filter_upwards [ha,hd] with t ha hd
  have hM : 0 ≤ 1-m := (sub_pos.2 hm').le
  rw [energy_inHalf_grouped (scaledAtom s) m t 0 0 hm.le ha
    (by simpa using hM) hd (by simpa using hM)]
  simp only [ray,c45,constBlock,one_mul,neg_one_mul,neg_zero,Real.exp_zero,mul_one,
    add_zero,Real.sin_pi_div_four,Real.cos_pi_div_four,pow_two]
  have hsqrt := Real.sq_sqrt hm.le
  have hm0 : Real.sqrt m * Real.sqrt m = m := by rw [←sq,hsqrt]
  rw [hm0]
  ring_nf

lemma height_generic (m s : ℝ) (hm : 0 < m) (hm' : m < 1) (hs : s ≠ 0) :
    heightCoef (softExp s) m = factor s * heightBulk m s := by
  let A := scaledAtomJet s (diagJ m 1)
  let B := scaledAtomJet s (diagJ m (-1))
  let P := scaledAtomJet s (crossJ m 1 c45 hm hm')
  let Q := scaledAtomJet s (crossJ m (-1) c45 hm hm')
  let R := scaledAtomJet s (crossJ m 1 (-c45) hm hm')
  let T := scaledAtomJet s (crossJ m (-1) (-c45) hm hm')
  let J := Jet4_congr_nhds (group_match m s hm hm')
    (((A.add B).add (Jet4.const (constBlock m s))).add ((((P.add Q).add R).add T).smul 4))
  let K := Jet4.congr (fun t => energy_affine s (inHalf m t 0 0))
    ((J.smul (factor s)).sub (Jet4.const (28/s)))
  have hdiag1 := diag_coeff m 1 hm
  have hdiagm := diag_coeff m (-1) hm
  have hcp1 := cross_coeff m 1 c45 hm hm'
  have hcpm := cross_coeff m (-1) c45 hm hm'
  have hcm1 := cross_coeff m 1 (-c45) hm hm'
  have hcmm := cross_coeff m (-1) (-c45) hm hm'
  simp only [heightCoef,cfLine,id_eq,Pi.zero_apply]
  rw [K.eq_iteratedDeriv_two]
  norm_num [Nat.factorial]
  simp only [K,J,Jet4.congr,Jet4_congr_nhds,Jet4.sub,Jet4.const,Jet4.smul,Jet4.add,
    A,B,P,Q,R,T,atom_c2 _ s hs,hdiag1.1,hdiag1.2.1,hdiag1.2.2,hdiagm.1,hdiagm.2.1,hdiagm.2.2,
    hcp1.1,hcp1.2.1,hcp1.2.2,hcpm.1,hcpm.2.1,hcpm.2.2,
    hcm1.1,hcm1.2.1,hcm1.2.2,hcmm.1,hcmm.2.1,hcmm.2.2]
  unfold heightBulk
  ring

end
end Sphere.Work.M546
