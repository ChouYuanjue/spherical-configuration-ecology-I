import SphereWork.M540.Expr

namespace Sphere.Work.M540

open Sphere Sphere.Tasks Filter Topology Sphere.Work.M540.Reused
noncomputable section

def qE : X := 1/(1+2*X.root 2)
def bE : X := X.root qE * X.exp X.v
def eE : X := X.root qE * X.exp (-X.v)
def kE : X := qE*(bE+eE)/(1+qE)
def sqE (x : X) : X := x*x
def dE : X := X.root (sqE kE + 1 - sqE bE - sqE eE) - kE
def aE : X := qE/dE
def rE (x : X) : X := X.root (1-sqE x)
def coE : X := (qE+dE*eE)/(rE dE*rE eE)
def siE : X := (qE+dE*bE)/(rE dE*rE bE)

def potE (t : X) : X := (X.exp (X.s*t)-1)/X.s

def crossE (x y c : X) : X :=
  2*(potE (-x*y + rE x*rE y*c)+potE (-x*y - rE x*rE y*c))

def energyE (a b d e co si : X) : X :=
  potE (2*sqE a-1)+potE (2*sqE d-1)+potE (2*sqE b-1)+potE (2*sqE e-1)+
  4*potE (a*d)+4*potE (b*e)+
  crossE a b co+crossE a e si+crossE d b si+crossE d e co

def curveE : X := energyE aE bE dE eE coE siE
def heightE : X := energyE bE (X.root qE) eE (X.root qE) (X.root 2/2) (X.root 2/2)

lemma q_interp (v s : ℝ) : X.eval qE v s = codeQ := by
  simp [qE,codeQ,X.eval]

private lemma ene_interp (a b d e co si : X) (v s : ℝ) :
    X.eval (energyE a b d e co si) v s =
      ringEnergy (softExp s) ⟨X.eval a v s,X.eval b v s,X.eval d v s,X.eval e v s,
        X.eval co v s,X.eval si v s⟩ := by
  simp [energyE,crossE,potE,rE,sqE,ringEnergy,pairSum,radius,softExp,X.eval,pow_two]

lemma curve_interp (v s : ℝ) :
    X.eval curveE v s = ringEnergy (softExp s) (curveData v) := by
  rw [curveE,ene_interp]
  simp [aE,bE,eE,dE,kE,coE,siE,rE,sqE,curveData,a,b,d,e,k,sc,cc,radicand,
    radius,X.eval,q_interp,pow_two]

lemma height_interp (v s : ℝ) :
    X.eval heightE v s = ringEnergy (softExp s) (heightData v) := by
  rw [heightE,ene_interp]
  simp [heightData,bE,eE,b,e,X.eval,q_interp]

def curve2 (S : IV) : IV := ivDivNat (X.box curveE S).c2 2
def curve4 (S : IV) : IV := ivDivNat (X.box curveE S).c4 24
def alphaBox (S : IV) : IV :=
  IJet.quot (X.box heightE S).c2 (X.box qE S).c0

lemma curve_bounds {S : IV} {s : ℝ} (hs : InIV S s) (hg : X.valid curveE S = true) :
    InIV (curve2 S) (curveCoef 2 s) ∧ InIV (curve4 S) (curveCoef 4 s) := by
  obtain ⟨J,hJ⟩ := X.sound curveE hs hg
  let K := J.congr ((curve_energy_eq (softExp s)).trans
    (Eventually.of_forall fun v => (curve_interp v s).symm))
  constructor
  · unfold curveCoef curve2
    rw [K.second]
    norm_num [Nat.factorial]
    exact inIV_ivDivNat (by decide : 0 < (2:ℕ)) hJ.t
  · unfold curveCoef curve4
    rw [K.fourth]
    norm_num [Nat.factorial]
    exact inIV_ivDivNat (by decide : 0 < (24:ℕ)) hJ.fo

lemma alpha_bound {S : IV} {s : ℝ} (hs : InIV S s) (hg : X.valid heightE S = true)
    (hq : X.valid qE S = true) (hp : IJet.positive (X.box qE S).c0) :
    InIV (alphaBox S) (eightAlpha s) := by
  obtain ⟨J,hJ⟩ := X.sound heightE hs hg
  obtain ⟨Q,hQ⟩ := X.sound qE hs hq
  let K := J.congr ((height_energy_eq (softExp s)).trans
    (Eventually.of_forall fun v => (height_interp v s).symm))
  have hq0 : InIV (X.box qE S).c0 codeQ := by
    rw [←q_interp 0 s, Q.h0]
    exact hQ.z
  unfold eightAlpha heightCoef cfLine
  change InIV (alphaBox S) (2*(iteratedDeriv 2 (fun v =>
    Energy (dot (softExp s)) (inHalf codeQ v 0 0)) 0 / ((2:ℕ).factorial : ℝ))/codeQ)
  have hh : (2:ℝ)*(J.c2 / ((2:ℕ).factorial : ℝ))/codeQ = J.c2/codeQ := by
    norm_num [Nat.factorial] <;> ring
  rw [K.second, show K.c2 = J.c2 from rfl, hh]
  simpa only [alphaBox] using IJet.quot_mem hJ.t hq0 hp

end
end Sphere.Work.M540
