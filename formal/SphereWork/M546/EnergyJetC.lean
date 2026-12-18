-- Adapted from formal/SphereWork/M547/EnergyJetC.lean at 51f875e1d5f9121d7e5706634e5beea0a985829f.
-- ChouYuanjue, repository CC BY-NC 4.0. Moved to the independent M546 namespace.
import SphereTasks.Part5
import SphereWork.M546.Jet4BaseC
import SphereWork.M546.EnergyC3

namespace Sphere.Work.M546.Reused
noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks Filter Topology

/-- Congruence of jets along an eventually-equal neighbourhood of 0. -/
def Jet4_congr_nhds {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 (0 : ℝ)] g) (J : Jet4 g) : Jet4 f :=
  let hx : ∀ᶠ x in 𝓝 (0 : ℝ), f =ᶠ[𝓝 x] g := h.eventually_nhds
  { c0 := J.c0
    c1 := J.c1
    c2 := J.c2
    c3 := J.c3
    c4 := J.c4
    f1 := J.f1
    f2 := J.f2
    f3 := J.f3
    h0 := by rw [h.self_of_nhds]; exact J.h0
    h1 := J.h1
    h2 := J.h2
    h3 := J.h3
    df0 := (J.df0.and hx).mono fun _ k => k.1.congr_of_eventuallyEq k.2
    df1 := J.df1
    df2 := J.df2
    df3 := J.df3 }

/-- Jet of a linear function `c * t`. -/
def jetLin (c : ℝ) : Jet4 (fun t : ℝ => c * t) :=
  Jet4.congr (fun t => by ring) (Jet4.smul c Jet4.idJet)

/-- Jet of `scaledAtom s ∘ x`. -/
def scaledAtomJet (s : ℝ) {x : ℝ → ℝ} (Jx : Jet4 x) :
    Jet4 (fun t => scaledAtom s (x t)) :=
  Jet4.congr (fun t => by unfold scaledAtom; ring)
    (Jet4.smul (1 / s) (Jet4.expJet ((Jx.sub (Jet4.const codeQ)).smul s)))

/-- The grouped energy expression with factored radii as a plain real function. -/
def curveFun (s cu cv b c : ℝ) (x : ℝ) : ℝ :=
  let A := Real.sqrt codeQ * Real.exp (cu * x)
  let B := Real.sqrt codeQ * Real.exp (cv * x)
  let H := Real.sqrt codeQ * Real.exp (-(cu * x))
  let E := Real.sqrt codeQ * Real.exp (-(cv * x))
  let rA := Real.sqrt (1 - codeQ) * Real.sqrt (1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (cu * x))))
  let rB := Real.sqrt (1 - codeQ) * Real.sqrt (1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (cv * x))))
  let rH := Real.sqrt (1 - codeQ) * Real.sqrt (1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (-(cu * x)))))
  let rE := Real.sqrt (1 - codeQ) * Real.sqrt (1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (-(cv * x)))))
  let cc := Real.cos (Real.pi / 4 + b * x + c * x ^ 2)
  let ss := Real.sin (Real.pi / 4 + b * x + c * x ^ 2)
  let fA2 := scaledAtom s (2 * (A * A) - 1)
  let fH2 := scaledAtom s (2 * (H * H) - 1)
  let fB2 := scaledAtom s (2 * (B * B) - 1)
  let fE2 := scaledAtom s (2 * (E * E) - 1)
  let fq := 8 * scaledAtom s codeQ
  let pAB := scaledAtom s (-(A * B) + rA * rB * cc)
  let mAB := scaledAtom s (-(A * B) - rA * rB * cc)
  let pAE := scaledAtom s (-(A * E) + rA * rE * ss)
  let mAE := scaledAtom s (-(A * E) - rA * rE * ss)
  let pHB := scaledAtom s (-(H * B) + rH * rB * ss)
  let mHB := scaledAtom s (-(H * B) - rH * rB * ss)
  let pHE := scaledAtom s (-(H * E) + rH * rE * cc)
  let mHE := scaledAtom s (-(H * E) - rH * rE * cc)
  let crossSum := ((pAB + mAB) + (pAE + mAE)) + ((pHB + mHB) + (pHE + mHE))
  ((((fA2 + fH2) + fB2) + fE2) + fq) + 2 * crossSum

def curveEnergyJet (s cu cv b c : ℝ) : Jet4 (curveFun s cu cv b c) := by
  let Ju : Jet4 (fun t : ℝ => cu * t) := jetLin cu
  let Jv : Jet4 (fun t : ℝ => cv * t) := jetLin cv
  let A : Jet4 (fun t : ℝ => Real.sqrt codeQ * Real.exp (cu * t)) :=
    Jet4.smul (Real.sqrt codeQ) Ju.expJet
  let B : Jet4 (fun t : ℝ => Real.sqrt codeQ * Real.exp (cv * t)) :=
    Jet4.smul (Real.sqrt codeQ) Jv.expJet
  let H : Jet4 (fun t : ℝ => Real.sqrt codeQ * Real.exp (-(cu * t))) :=
    Jet4.smul (Real.sqrt codeQ) (Ju.neg.expJet)
  let E : Jet4 (fun t : ℝ => Real.sqrt codeQ * Real.exp (-(cv * t))) :=
    Jet4.smul (Real.sqrt codeQ) (Jv.neg.expJet)
  have hA0 : A.c0 = Real.sqrt codeQ := by
    simp [A, Ju, jetLin, Jet4.smul, Jet4.expJet, Jet4.idJet, Jet4.congr]
  have hB0 : B.c0 = Real.sqrt codeQ := by
    simp [B, Jv, jetLin, Jet4.smul, Jet4.expJet, Jet4.idJet, Jet4.congr]
  have hH0 : H.c0 = Real.sqrt codeQ := by
    simp [H, Ju, jetLin, Jet4.smul, Jet4.expJet, Jet4.neg, Jet4.idJet, Jet4.congr]
  have hE0 : E.c0 = Real.sqrt codeQ := by
    simp [E, Jv, jetLin, Jet4.smul, Jet4.expJet, Jet4.neg, Jet4.idJet, Jet4.congr]
  have hsq : Real.sqrt codeQ ^ 2 = codeQ := Real.sq_sqrt codeQ_pos_C.le
  have hmul : Real.sqrt codeQ * Real.sqrt codeQ = codeQ := Real.mul_self_sqrt codeQ_pos_C.le
  have hpos : 0 < 1 - codeQ := one_sub_codeQ_pos_C
  let XU := (Ju.smul 2).expJet
  let XV := (Jv.smul 2).expJet
  let XNU := (Ju.neg.smul 2).expJet
  let XNV := (Jv.neg.smul 2).expJet
  let gU := Jet4.add (Jet4.const 1) (Jet4.smul (codeQ / (1 - codeQ)) (Jet4.sub (Jet4.const 1) XU))
  let gV := Jet4.add (Jet4.const 1) (Jet4.smul (codeQ / (1 - codeQ)) (Jet4.sub (Jet4.const 1) XV))
  let gNU := Jet4.add (Jet4.const 1) (Jet4.smul (codeQ / (1 - codeQ)) (Jet4.sub (Jet4.const 1) XNU))
  let gNV := Jet4.add (Jet4.const 1) (Jet4.smul (codeQ / (1 - codeQ)) (Jet4.sub (Jet4.const 1) XNV))
  have hgU : 0 < gU.c0 := by simp [gU, Jet4.add, Jet4.const, Jet4.smul, Jet4.sub, XU, Ju, jetLin, Jet4.idJet, Jet4.congr, Jet4.expJet]
  have hgV : 0 < gV.c0 := by simp [gV, Jet4.add, Jet4.const, Jet4.smul, Jet4.sub, XV, Jv, jetLin, Jet4.idJet, Jet4.congr, Jet4.expJet]
  have hgNU : 0 < gNU.c0 := by simp [gNU, Jet4.add, Jet4.const, Jet4.smul, Jet4.sub, XNU, Ju, jetLin, Jet4.neg, Jet4.idJet, Jet4.congr, Jet4.expJet]
  have hgNV : 0 < gNV.c0 := by simp [gNV, Jet4.add, Jet4.const, Jet4.smul, Jet4.sub, XNV, Jv, jetLin, Jet4.neg, Jet4.idJet, Jet4.congr, Jet4.expJet]
  let rA := Jet4.smul (Real.sqrt (1 - codeQ)) (Jet4.sqrtJet gU hgU)
  let rB := Jet4.smul (Real.sqrt (1 - codeQ)) (Jet4.sqrtJet gV hgV)
  let rH := Jet4.smul (Real.sqrt (1 - codeQ)) (Jet4.sqrtJet gNU hgNU)
  let rE := Jet4.smul (Real.sqrt (1 - codeQ)) (Jet4.sqrtJet gNV hgNV)
  let cT :=
    Jet4.cosQuadJet (Real.pi / 4) b c
  let sT :=
    Jet4.sinQuadJet (Real.pi / 4) b c
  let fA2 := scaledAtomJet s (Jet4.sub (Jet4.smul 2 (Jet4.mul A A)) (Jet4.const 1))
  let fH2 := scaledAtomJet s (Jet4.sub (Jet4.smul 2 (Jet4.mul H H)) (Jet4.const 1))
  let fB2 := scaledAtomJet s (Jet4.sub (Jet4.smul 2 (Jet4.mul B B)) (Jet4.const 1))
  let fE2 := scaledAtomJet s (Jet4.sub (Jet4.smul 2 (Jet4.mul E E)) (Jet4.const 1))
  let fq := Jet4.smul 8 (scaledAtomJet s (Jet4.const codeQ))
  let AB := Jet4.mul A B
  let AE := Jet4.mul A E
  let HB := Jet4.mul H B
  let HE := Jet4.mul H E
  let rAB := Jet4.mul rA rB
  let rAE := Jet4.mul rA rE
  let rHB := Jet4.mul rH rB
  let rHE := Jet4.mul rH rE
  let pAB := Jet4.add (Jet4.neg AB) (Jet4.mul rAB cT)
  let mAB := Jet4.sub (Jet4.neg AB) (Jet4.mul rAB cT)
  let pAE := Jet4.add (Jet4.neg AE) (Jet4.mul rAE sT)
  let mAE := Jet4.sub (Jet4.neg AE) (Jet4.mul rAE sT)
  let pHB := Jet4.add (Jet4.neg HB) (Jet4.mul rHB sT)
  let mHB := Jet4.sub (Jet4.neg HB) (Jet4.mul rHB sT)
  let pHE := Jet4.add (Jet4.neg HE) (Jet4.mul rHE cT)
  let mHE := Jet4.sub (Jet4.neg HE) (Jet4.mul rHE cT)
  let crossSum :=
    Jet4.add (Jet4.add (Jet4.add (scaledAtomJet s pAB) (scaledAtomJet s mAB))
      (Jet4.add (scaledAtomJet s pAE) (scaledAtomJet s mAE)))
      (Jet4.add (Jet4.add (scaledAtomJet s pHB) (scaledAtomJet s mHB))
        (Jet4.add (scaledAtomJet s pHE) (scaledAtomJet s mHE)))
  let total := Jet4.add (Jet4.add (Jet4.add (Jet4.add (Jet4.add fA2 fH2) fB2) fE2) fq)
    (Jet4.smul 2 crossSum)
  exact total

end
end Sphere.Work.M546.Reused

namespace Sphere.Work.M546.Reused
noncomputable section
open Filter Topology
open Sphere Sphere.Tasks

lemma sqrt_one_sub_factor (u : ℝ)
    (hu : 0 ≤ 1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * u))) :
    Real.sqrt (1 - (Real.sqrt codeQ * Real.exp u) ^ 2) =
      Real.sqrt (1 - codeQ) * Real.sqrt (1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * u))) := by
  rw [← Real.sqrt_mul one_sub_codeQ_pos_C.le]
  congr 1
  have h1q : (1 - codeQ) ≠ 0 := one_sub_codeQ_pos_C.ne'
  have hexp : Real.exp (2 * u) = Real.exp u ^ 2 := by
    rw [show (2 : ℝ) * u = u + u by ring, Real.exp_add, sq]
  rw [hexp, mul_pow, Real.sq_sqrt codeQ_pos_C.le]
  field_simp [h1q]
  ring

lemma curveEnergyJet_sound (s cu cv b c : ℝ) :
    ∃ J : Jet4 (fun t : ℝ => Energy (dot (scaledAtom s))
      (inHalf codeQ (cu * t) (cv * t) (b * t + c * t ^ 2))),
      J.c2 = (curveEnergyJet s cu cv b c).c2 ∧
      J.c4 = (curveEnergyJet s cu cv b c).c4 := by
  have hM : 0 ≤ codeQ := codeQ_pos_C.le
  have hcont_u : ContinuousAt (fun t : ℝ => 1 - codeQ * Real.exp (cu * t) ^ 2) 0 := by fun_prop
  have hcont_v : ContinuousAt (fun t : ℝ => 1 - codeQ * Real.exp (cv * t) ^ 2) 0 := by fun_prop
  have hcont_nu : ContinuousAt (fun t : ℝ => 1 - codeQ * Real.exp (-(cu * t)) ^ 2) 0 := by fun_prop
  have hcont_nv : ContinuousAt (fun t : ℝ => 1 - codeQ * Real.exp (-(cv * t)) ^ 2) 0 := by fun_prop
  have ha : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 - codeQ * Real.exp (cu * t) ^ 2 :=
    hcont_u.eventually (Ici_mem_nhds (by simpa using codeQ_lt_one_C))
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 - codeQ * Real.exp (cv * t) ^ 2 :=
    hcont_v.eventually (Ici_mem_nhds (by simpa using codeQ_lt_one_C))
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 - codeQ * Real.exp (-(cu * t)) ^ 2 :=
    hcont_nu.eventually (Ici_mem_nhds (by simpa using codeQ_lt_one_C))
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 - codeQ * Real.exp (-(cv * t)) ^ 2 :=
    hcont_nv.eventually (Ici_mem_nhds (by simpa using codeQ_lt_one_C))
  have hfunU : ContinuousAt (fun t : ℝ => 1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (cu * t)))) 0 := by fun_prop
  have hfunV : ContinuousAt (fun t : ℝ => 1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (cv * t)))) 0 := by fun_prop
  have hfunNU : ContinuousAt (fun t : ℝ => 1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (-(cu * t))))) 0 := by fun_prop
  have hfunNV : ContinuousAt (fun t : ℝ => 1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (-(cv * t))))) 0 := by fun_prop
  have hgUpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (cu * t))) :=
    hfunU.eventually (Ici_mem_nhds (by simp))
  have hgVpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (cv * t))) :=
    hfunV.eventually (Ici_mem_nhds (by simp))
  have hgNUpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (-(cu * t)))) :=
    hfunNU.eventually (Ici_mem_nhds (by simp))
  have hgNVpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 + codeQ / (1 - codeQ) * (1 - Real.exp (2 * (-(cv * t)))) :=
    hfunNV.eventually (Ici_mem_nhds (by simp))
  have heq : (fun t : ℝ => Energy (dot (scaledAtom s))
      (inHalf codeQ (cu * t) (cv * t) (b * t + c * t ^ 2))) =ᶠ[𝓝 (0 : ℝ)]
      curveFun s cu cv b c := by
    filter_upwards [ha, hb, hh, he, hgUpos, hgVpos, hgNUpos, hgNVpos] with t h1 h2 h3 h4 h5 h6 h7 h8
    rw [energy_inHalf_grouped (scaledAtom s) codeQ (cu * t) (cv * t) (b * t + c * t ^ 2) hM h1 h2 h3 h4]
    simp only [curveFun]
    rw [sqrt_one_sub_factor (cu * t) h5, sqrt_one_sub_factor (cv * t) h6,
        sqrt_one_sub_factor (-(cu * t)) h7, sqrt_one_sub_factor (-(cv * t)) h8]
    ring
  let J : Jet4 (fun t : ℝ => Energy (dot (scaledAtom s))
      (inHalf codeQ (cu * t) (cv * t) (b * t + c * t ^ 2))) :=
    Jet4_congr_nhds heq (curveEnergyJet s cu cv b c)
  exact ⟨J, rfl, rfl⟩

end
end Sphere.Work.M546.Reused
