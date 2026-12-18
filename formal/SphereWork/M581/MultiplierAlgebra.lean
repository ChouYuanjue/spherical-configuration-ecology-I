import SphereTasks.Part5

namespace Sphere.Proofs.M581Work

noncomputable section

def flatSq (x : ℝ) : ℝ := (1 - x) / 2

/- The squared heights of the two orbits are x and y. Matching the
   horizontal and vertical components of the radial force gives a pair
   of linear equations at these two distinct arguments. -/
def sourceTerm (q x u : ℝ) : ℝ := (2 / q) * flatSq x * x * u

def slope (q x y u v : ℝ) : ℝ :=
  (sourceTerm q x u - sourceTerm q y v) / (x - y)

def coeffZ (q x y u v : ℝ) : ℝ :=
  2 * (x * slope q x y u v - sourceTerm q x u)

def coeffXY (q x y u v : ℝ) : ℝ :=
  slope q x y u v - coeffZ q x y u v / 2

def weightFlat (q x y u v d : ℝ) : ℝ :=
  (coeffXY q x y u v + coeffZ q x y u v - 2*d) / 2

def weightTall (q x y u v d : ℝ) : ℝ :=
  coeffXY q x y u v - d

theorem slope_mul (q x y u v : ℝ) (hxy : x ≠ y) :
    slope q x y u v * (x - y) = sourceTerm q x u - sourceTerm q y v := by
  unfold slope
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)

theorem coeff_equations (q x y u v : ℝ) (hxy : x ≠ y) :
    x * coeffXY q x y u v - flatSq x * coeffZ q x y u v = sourceTerm q x u ∧
    y * coeffXY q x y u v - flatSq y * coeffZ q x y u v = sourceTerm q y v := by
  have hs := slope_mul q x y u v hxy
  constructor <;> unfold coeffXY coeffZ flatSq
  · ring
  · linear_combination -hs

theorem contact_coeffs (q x y u v d : ℝ) :
    d + weightTall q x y u v d = coeffXY q x y u v ∧
    d + 2 * weightFlat q x y u v d - weightTall q x y u v d = coeffZ q x y u v := by
  constructor <;> simp only [weightTall, weightFlat] <;> ring

def quadraticSource (x : ℝ) : ℝ := 2 * (3*x - 1)

theorem quadratic_coeffs (q x y : ℝ) (hq : q ≠ 0) (hxy : x ≠ y)
    (hsum : x + y = 1 - 3*q^2) (hprod : x*y = q^2) :
    coeffXY q x y (quadraticSource x) (quadraticSource y) = 8*q*(2 - 9*q^2) ∧
    coeffZ q x y (quadraticSource x) (quadraticSource y) = 4*q*(1 + 9*q^2) := by
  have hsumSq : x^2 + x*y + y^2 = (1-3*q^2)^2 - q^2 := by
    rw [← hsum, ← hprod]
    ring
  have hpoly : (2/q) * (-3*(x^2+x*y+y^2) + 4*(x+y) - 1) =
      18*q*(1 - 3*q^2) := by
    rw [hsumSq, hsum]
    field_simp [hq]; ring
  have hfactor := calc
    sourceTerm q x (quadraticSource x) - sourceTerm q y (quadraticSource y) =
        (x-y) * ((2/q) * (-3*(x^2+x*y+y^2) + 4*(x+y) - 1)) := by
      unfold sourceTerm flatSq quadraticSource
      ring
    _ = (x-y) * (18*q*(1 - 3*q^2)) := by rw [hpoly]
  have hs : slope q x y (quadraticSource x) (quadraticSource y) =
      18*q*(1 - 3*q^2) := by
    unfold slope
    apply (div_eq_iff (sub_ne_zero.mpr hxy)).2
    rw [hfactor]
    ring
  have hz : coeffZ q x y (quadraticSource x) (quadraticSource y) = 4*q*(1 + 9*q^2) := by
    unfold coeffZ
    rw [hs, ← hpoly]
    calc
      _ = 2*((2/q)*(x*y)*(4-3*(x+y))) := by
        unfold sourceTerm flatSq quadraticSource
        ring
      _ = _ := by rw [hprod, hsum]; field_simp [hq]; ring
  exact ⟨by unfold coeffXY; rw [hs, hz]; ring, hz⟩

theorem quadratic_weights (q x y : ℝ) (hq : q ≠ 0) (hxy : x ≠ y)
    (hsum : x + y = 1 - 3*q^2) (hprod : x*y = q^2) :
    weightFlat q x y (quadraticSource x) (quadraticSource y) (8*q) = 2*q*(1 - 9*q^2) ∧
    weightTall q x y (quadraticSource x) (quadraticSource y) (8*q) = 8*q*(1 - 9*q^2) := by
  obtain ⟨hp,hz⟩ := quadratic_coeffs q x y hq hxy hsum hprod
  constructor
  · unfold weightFlat
    rw [hp,hz]
    ring
  · unfold weightTall
    rw [hp]
    ring

theorem solve_contact_derivatives (q x y s t : ℝ)
    (hq : q ≠ 0) (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : flatSq x ≠ 0) (hy' : flatSq y ≠ 0) :
    ∃ a b : ℝ, -(q/2)*(a/flatSq x + b/flatSq y) = s ∧
      (q/2)*(a/x + b/y) = t := by
  let p := -(2/q)*s
  let r := (2/q)*t
  let α := (p - y*(p+2*r)) / (x-y)
  let β := (p+2*r)-α
  have he : α*(x-y) = p-y*(p+2*r) := by
    unfold α
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)
  have e₁ : x*α+y*β=p := by
    dsimp only [β]
    linear_combination he
  have e₂ : flatSq x*α+flatSq y*β=r := by
    unfold flatSq
    dsimp only [β] at e₁ ⊢
    linear_combination -e₁/2
  refine ⟨flatSq x*x*α,flatSq y*y*β,?_,?_⟩
  · have ea : flatSq x*x*α / flatSq x = x*α := by field_simp [hx']
    have eb : flatSq y*y*β / flatSq y = y*β := by field_simp [hy']
    rw [ea,eb,e₁]
    unfold p
    field_simp [hq]
  · have ea : flatSq x*x*α / x = flatSq x*α := by field_simp [hx]
    have eb : flatSq y*y*β / y = flatSq y*β := by field_simp [hy]
    rw [ea,eb,e₂]
    unfold r
    field_simp [hq]

end
end Sphere.Proofs.M581Work
