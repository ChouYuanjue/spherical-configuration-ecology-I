import SphereWork.M549.Family
import SphereWork.M549.Repair

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-- The three scaled coordinates are X, Y and W. -/
abbrev Coord := ℝ × ℝ × ℝ

def cap (δ : ℝ) := codeQ + δ
def radius (δ : ℝ) := eightL * δ
def uh (z : Coord) := (z.1+z.2.1)/2
def vh (z : Coord) := (z.1-z.2.1)/2
def stretch (δ : ℝ) (z : Coord) : Coord :=
  (radius δ * uh z,radius δ * vh z,radius δ ^ 2 * z.2.2)
def params (δ : ℝ) (z : Coord) : P4 := (cap δ,stretch δ z)
def shapeAt (δ : ℝ) (z : Coord) := inHalf (cap δ) (radius δ * uh z)
  (radius δ * vh z) (radius δ ^ 2 * z.2.2)

lemma K_pos : 0 < eightK := by unfold eightK; positivity
lemma L_pos : 0 < eightL := by
  have hk := K_pos
  have hq := q_pos
  unfold eightL
  positivity
lemma rad_pos {δ : ℝ} (h : 0 < δ) : 0 < radius δ := mul_pos L_pos h

@[simp] lemma cap_zero : cap 0 = codeQ := add_zero _
@[simp] lemma radius_zero : radius 0 = 0 := mul_zero _
@[simp] lemma stretch_zero (z : Coord) : stretch 0 z = 0 := by simp [stretch]
@[simp] lemma params_zero (z : Coord) : params 0 z = base := by simp [params]; rfl
@[simp] lemma shapeAt_zero (z : Coord) : shapeAt 0 z = optEight := by
  simp [shapeAt,optEight_inHalf]

lemma params_smooth : ContDiff ℝ ∞ (Function.uncurry params) := by
  unfold Function.uncurry params stretch radius cap uh vh
  fun_prop

lemma params_tendsto (z : Coord) : Tendsto (Function.uncurry params) (𝓝 (0,z)) (𝓝 base) := by
  simpa using params_smooth.continuous.tendsto ((0:ℝ),z)

lemma shapeAt_smooth (z : Coord) : ContDiffAt ℝ ∞ (Function.uncurry shapeAt) (0,z) := by
  let T := Function.uncurry params
  have c : ContDiffAt ℝ ∞ T (0,z) := params_smooth.contDiffAt
  refine half_smooth (M := fun p => (T p).1) (u := fun p => (T p).2.1)
    (v := fun p => (T p).2.2.1) (ψ := fun p => (T p).2.2.2) c.fst c.snd.fst
    c.snd.snd.fst c.snd.snd.snd ?_ ?_ ?_ ?_ <;> simp [T,base,q_pos,q_lt_one]

lemma shapeAt_tendsto (z : Coord) :
    Tendsto (Function.uncurry shapeAt) (𝓝 (0,z)) (𝓝 optEight) := by
  simpa using (shapeAt_smooth z).continuousAt.tendsto

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

def J (δ : ℝ) := halfFn (P.g δ) (cap δ)
def a := (quarticData (P.g 0)).1
def b := (quarticData (P.g 0)).2
def d := Jet.D (P.J 0) 0 0 0
def tcoef := Jet.C (P.J 0) 0 0 / (8 * P.d)
def adjust (z : Coord) := z.2.2 + P.tcoef * (z.1 ^ 2 - z.2.1 ^ 2)
def limitCost (z : Coord) := squareCost ℓ P.a P.b (z.1^2) (z.2.1^2) + P.d * P.adjust z ^ 2

def cost (δ : ℝ) (z : Coord) :=
  let h := P.J δ
  let t := stretch δ z
  let x := uh z
  let y := vh z
  let w := z.2.2
  2*ℓ*(x^2+y^2) + x^4 * Jet.U h t.1 + y^4 * Jet.U h t.2.1 +
    x^2*y^2*Jet.V h t.1 t.2.1 + x*y*w*Jet.C h t.1 t.2.1 +
    w^2*Jet.D h t.1 t.2.1 t.2.2

lemma jet_smooth : Jet.Smooth P.J 0 :=
  halfFn_smooth (f := P.g) (M := cap) (by unfold cap; fun_prop)
    (by rw [cap_zero]; exact q_pos) (by rw [cap_zero]; exact q_lt_one) P.smooth

lemma dpos : 0 < P.d := by
  rw [d,J,cap_zero,← Jet.twist_eq (P.whole 0)]
  exact P.twist

lemma tunedJet : ∀ᶠ δ in 𝓝 (0:ℝ), Jet.A (P.J δ) = 2*ℓ*radius δ^2 := by
  filter_upwards [P.tuned,cap_near] with δ hδ r
  exact (Jet.height_eq (P.whole δ) r.1 r.2).symm.trans hδ

lemma exact_cost {δ : ℝ} (hδ : Jet.A (P.J δ) = 2*ℓ*radius δ^2) (z : Coord) :
    Energy (dot (P.g δ)) (shapeAt δ z) = P.J δ 0 0 0 + radius δ^4 * P.cost δ z := by
  have sym : Jet.Sym (P.J δ) := Jet.symm _ _
  change P.J δ (stretch δ z).1 (stretch δ z).2.1 (stretch δ z).2.2 = _
  rw [sym.expansion,hδ]
  dsimp only [cost,stretch]
  ring

lemma jets :
    let u := Jet.U (P.J 0) 0
    let r := Jet.V (P.J 0) 0 0 - Jet.C (P.J 0) 0 0 ^ 2 / (4*P.d)
    P.a = (2*u+r)/16 ∧ P.b = (12*u-2*r)/16 := by
  simp only [a,b,J,d,cap_zero,jet_quartic (P.whole 0),and_self]

lemma cost_zero (z : Coord) : P.cost 0 z = P.limitCost z := by
  obtain ⟨ha,hb⟩ := P.jets
  simp only [limitCost,adjust,tcoef,cost,stretch_zero,Prod.fst_zero,Prod.snd_zero,
    squareCost,ha,hb,uh,vh]
  change _ + z.2.2 ^ 2 * P.d = _
  have hd := P.dpos
  field_simp
  ring


lemma cost_smooth (z : Coord) : ContDiffAt ℝ ∞ (Function.uncurry P.cost) (0,z) := by
  let T := fun p : ℝ × Coord => stretch p.1 p.2
  have ct : ContDiffAt ℝ ∞ T (0,z) := params_smooth.contDiffAt.snd
  have t0 : T (0,z) = 0 := stretch_zero z
  have u (i : ℝ × Coord → ℝ) (hi : ContDiffAt ℝ ∞ i (0,z)) (e : i (0,z) = 0) :
      ContDiffAt ℝ ∞ (fun p => Jet.U (P.J p.1) (i p)) (0,z) := by
    have h := P.jet_smooth.smoothU
    rw [← show ((0:ℝ),i (0,z)) = (0,0) by rw [e]] at h
    exact h.comp (f := fun p => (p.1,i p)) (0,z) (contDiffAt_fst.prodMk hi)
  have u₁ := u (fun p => (T p).1) ct.fst (by rw [t0]; rfl)
  have u₂ := u (fun p => (T p).2.1) ct.snd.fst (by rw [t0]; rfl)
  let K := fun p : ℝ × Coord => (p.1,(T p).1,(T p).2.1)
  have ck : ContDiffAt ℝ ∞ K (0,z) := contDiffAt_fst.prodMk (ct.fst.prodMk ct.snd.fst)
  have k0 : K (0,z) = (0,0,0) := by simp [K,t0]
  have hv := P.jet_smooth.smoothV
  have hc := P.jet_smooth.smoothC
  rw [← k0] at hv hc
  have v := hv.comp _ ck
  have c := hc.comp _ ck
  let Y := fun p : ℝ × Coord => (p.1,T p)
  have cy : ContDiffAt ℝ ∞ Y (0,z) := contDiffAt_fst.prodMk ct
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × Coord => Jet.D (P.J p.1) p.2.1 p.2.2.1 p.2.2.2)
      (Y (0,z)) := by
    rw [show Y (0,z) = (0,0,0,0) by simp [Y,t0]; rfl]
    exact P.jet_smooth.smoothD
  have d := hd.comp _ cy
  have x : ContDiffAt ℝ ∞ (fun p : ℝ × Coord => uh p.2) (0,z) := by unfold uh; fun_prop
  have y : ContDiffAt ℝ ∞ (fun p : ℝ × Coord => vh p.2) (0,z) := by unfold vh; fun_prop
  have w : ContDiffAt ℝ ∞ (fun p : ℝ × Coord => p.2.2.2) (0,z) := by fun_prop
  exact (((((contDiffAt_const.mul ((x.pow 2).add (y.pow 2))).add ((x.pow 4).mul u₁)).add
    ((y.pow 4).mul u₂)).add (((x.pow 2).mul (y.pow 2)).mul v)).add
    (((x.mul y).mul w).mul c)).add ((w.pow 2).mul d)

end Family

end Sphere.Proofs.M549Work
