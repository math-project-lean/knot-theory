import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeGram

/-! Explicit three-dimensional Gram–Schmidt in coefficient space. The
bilinear form is a parameter; no inner-product or norm instance is changed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration

/-- The first fixed coefficient vector. -/
def gsThreeFirst : R3 := Pi.single 0 1

/-- First orthogonal subtraction in the supplied actual coefficient pairing. -/
def gsThreeSecond (B : LinearMap.BilinForm ℝ R3) : R3 :=
  Pi.single 1 1 - (B gsThreeFirst (Pi.single 1 1) / B gsThreeFirst gsThreeFirst) • gsThreeFirst

/-- Second orthogonal subtraction, using the already orthogonal first two vectors. -/
def gsThreeThird (B : LinearMap.BilinForm ℝ R3) : R3 :=
  Pi.single 2 1 - (B gsThreeFirst (Pi.single 2 1) / B gsThreeFirst gsThreeFirst) • gsThreeFirst -
    (B (gsThreeSecond B) (Pi.single 2 1) / B (gsThreeSecond B) (gsThreeSecond B)) • gsThreeSecond B

theorem gsThreeFirst_zero : gsThreeFirst 0 = 1 := by simp [gsThreeFirst]
theorem gsThreeFirst_one : gsThreeFirst 1 = 0 := by simp [gsThreeFirst]
theorem gsThreeFirst_two : gsThreeFirst 2 = 0 := by simp [gsThreeFirst]

theorem gsThreeSecond_one (B : LinearMap.BilinForm ℝ R3) : gsThreeSecond B 1 = 1 := by
  simp [gsThreeSecond, gsThreeFirst]

theorem gsThreeSecond_two (B : LinearMap.BilinForm ℝ R3) : gsThreeSecond B 2 = 0 := by
  simp [gsThreeSecond, gsThreeFirst]

theorem gsThreeThird_two (B : LinearMap.BilinForm ℝ R3) : gsThreeThird B 2 = 1 := by
  simp [gsThreeThird, gsThreeSecond, gsThreeFirst]

/-- Unnormalized triangular three-frame. It is nonzero independently of positivity. -/
def gsThreeRaw (B : LinearMap.BilinForm ℝ R3) : Fin 3 → R3 :=
  ![gsThreeFirst, gsThreeSecond B, gsThreeThird B]

theorem gsThreeRaw_ne_zero (B : LinearMap.BilinForm ℝ R3) (i : Fin 3) : gsThreeRaw B i ≠ 0 := by
  fin_cases i
  · change gsThreeFirst ≠ 0
    intro h
    have he := congrFun h 0
    rw [gsThreeFirst_zero] at he
    exact one_ne_zero he
  · change gsThreeSecond B ≠ 0
    intro h
    have he := congrFun h 1
    rw [gsThreeSecond_one] at he
    exact one_ne_zero he
  · change gsThreeThird B ≠ 0
    intro h
    have he := congrFun h 2
    rw [gsThreeThird_two] at he
    exact one_ne_zero he

/-- Actual positive square-root length in the supplied bilinear form. -/
def gsThreeLength (B : LinearMap.BilinForm ℝ R3) (i : Fin 3) : ℝ :=
  Real.sqrt (B (gsThreeRaw B i) (gsThreeRaw B i))

theorem gsThreeLength_pos (B : LinearMap.BilinForm ℝ R3) (hB : B.toQuadraticMap.PosDef)
    (i : Fin 3) : 0 < gsThreeLength B i :=
  Real.sqrt_pos.mpr (hB _ (gsThreeRaw_ne_zero B i))

theorem gsThree_first_second (B : LinearMap.BilinForm ℝ R3) (hB : B.toQuadraticMap.PosDef) :
    B gsThreeFirst (gsThreeSecond B) = 0 := by
  have h0 : B gsThreeFirst gsThreeFirst ≠ 0 := (hB _ (gsThreeRaw_ne_zero B 0)).ne'
  simp only [gsThreeSecond, map_sub, map_smul, smul_eq_mul]
  rw [div_mul_cancel₀ _ h0, sub_self]

theorem gsThree_first_third (B : LinearMap.BilinForm ℝ R3) (hB : B.toQuadraticMap.PosDef) :
    B gsThreeFirst (gsThreeThird B) = 0 := by
  have h0 : B gsThreeFirst gsThreeFirst ≠ 0 := (hB _ (gsThreeRaw_ne_zero B 0)).ne'
  simp only [gsThreeThird, map_sub, map_smul, smul_eq_mul, gsThree_first_second B hB,
    mul_zero, sub_zero]
  rw [div_mul_cancel₀ _ h0, sub_self]

theorem gsThree_second_third (B : LinearMap.BilinForm ℝ R3) (hs : B.IsSymm)
    (hB : B.toQuadraticMap.PosDef) : B (gsThreeSecond B) (gsThreeThird B) = 0 := by
  have h1 : B (gsThreeSecond B) (gsThreeSecond B) ≠ 0 := (hB _ (gsThreeRaw_ne_zero B 1)).ne'
  have h10 : B (gsThreeSecond B) gsThreeFirst = 0 :=
    (hs.eq _ _).trans (gsThree_first_second B hB)
  simp only [gsThreeThird, map_sub, map_smul, smul_eq_mul, h10, mul_zero, sub_zero]
  rw [div_mul_cancel₀ _ h1, sub_self]

end KnotHolonomy.Dots.Development.SphereIntegration
