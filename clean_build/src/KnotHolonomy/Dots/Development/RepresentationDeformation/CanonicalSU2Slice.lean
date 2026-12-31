import KnotHolonomy.Dots.Development.RepresentationDeformation.ParabolicNormalization

/-! A genuine real infinitesimal slice for the actual canonical SU2 pair.
After fixing the first generator, the fixed-trace second-generator tangent is
spanned by one actual residual diagonal coboundary and the literal X(i) vector.
The final nonvanishing of the relator on X(i) is not assumed in this file's
slice theorem and remains a separate scheme-sensitive computation. -/

noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.RepresentationDeformation
attribute [local instance] LieRing.ofAssociativeRing
open KnotHolonomy.Family

def diagonalLie : su2 := ⟨H, H_mem_su2⟩
def transverseLie : su2 := ⟨X Complex.I, X_mem_su2 Complex.I⟩

def transverseAssignment : CPresentation.Generator → su2
  | .a => 0
  | .b => transverseLie

theorem diagonalGauge_meridian (θ : ℝ) :
    adjointDifference (SU2Characters.meridian θ) diagonalLie = 0 := by
  have hc : (SU2Characters.meridian θ : Matrix2) * H =
      H * (SU2Characters.meridian θ : Matrix2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SU2Characters.meridian_coe, SU2Characters.meridianMatrix, H,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hi : (SU2Characters.meridian θ : Matrix2) *
      ((SU2Characters.meridian θ)⁻¹ : SU2) = 1 := by
    change ((SU2Characters.meridian θ * (SU2Characters.meridian θ)⁻¹ : SU2) : Matrix2) = 1
    simp
  apply Subtype.ext
  change (SU2Characters.meridian θ : Matrix2) * H *
    ((SU2Characters.meridian θ)⁻¹ : SU2) - H = 0
  rw [hc, mul_assoc, hi, mul_one, sub_self]

theorem trace_coordinate_partner (θ y : ℝ) (p : ℝ × ℂ) :
    Matrix.trace (coordinateMatrix p * SU2Characters.partnerMatrix θ y) =
      (((-2 * Real.sin θ) *
        (SU2Characters.coordinate θ y * p.1 + SU2Characters.radius θ y * p.2.re) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.trace_fin_two, coordinateMatrix,
      SU2Characters.partnerMatrix, Complex.mul_re, Complex.mul_im]
  all_goals ring

/-- The residual diagonal gauge has a provably nonzero diagonal coordinate. -/
theorem partner_diagonalGauge_coordinate (θ y : ℝ) (hq : |SU2Characters.coordinate θ y| < 1) :
    (matrixCoordinates (adjointDifference (SU2Characters.partner θ y hq) diagonalLie)).1 =
      -2 * SU2Characters.radius θ y ^ 2 * Real.sin θ ^ 2 := by
  change (((SU2Characters.partnerMatrix θ y * H * (SU2Characters.partnerMatrix θ y)ᴴ - H) 0 0).im) = _
  simp [SU2Characters.partnerMatrix, H,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose,
    Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq θ,
    congrArg (fun r : ℝ => r * Real.sin θ ^ 2) (SU2Characters.radius_sq hq)]

theorem partner_diagonalGauge_coordinate_ne_zero (θ y : ℝ)
    (hθ : 0 < θ) (hθhi : θ ≤ Real.pi / 2) (hq : |SU2Characters.coordinate θ y| < 1) :
    (matrixCoordinates (adjointDifference (SU2Characters.partner θ y hq) diagonalLie)).1 ≠ 0 := by
  rw [partner_diagonalGauge_coordinate]
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (ne_of_gt (SU2Characters.radius_pos hq))))
    (pow_ne_zero 2 (ne_of_gt (SU2Characters.sin_pos hθ hθhi)))

theorem su2_pure_transverse (Y : su2) (hdiag : (matrixCoordinates Y).1 = 0)
    (hreal : (matrixCoordinates Y).2.re = 0) :
    Y = (matrixCoordinates Y).2.im • transverseLie := by
  apply coordinateEquiv.symm.injective
  rw [map_smul]
  change matrixCoordinates Y = (matrixCoordinates Y).2.im • (0, Complex.I)
  apply Prod.ext
  · simpa using hdiag
  · apply Complex.ext <;> simp [Complex.real_smul, hreal]

/-- Every actual fixed-trace tangent splits into the residual gauge direction
and X(i), with real coefficients. No relator equation is needed for this slice. -/
theorem fixedTrace_partner_slice (θ y : ℝ) (hθ : 0 < θ) (hθhi : θ ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate θ y| < 1) (Y : su2)
    (htrace : Matrix.trace ((Y : Matrix2) * (SU2Characters.partner θ y hq : Matrix2)) = 0) :
    ∃ c d : ℝ, Y = c • adjointDifference (SU2Characters.partner θ y hq) diagonalLie + d • transverseLie := by
  let Z := adjointDifference (SU2Characters.partner θ y hq) diagonalLie
  let c := (matrixCoordinates Y).1 / (matrixCoordinates Z).1
  let Y' := Y - c • Z
  have hz : (matrixCoordinates Z).1 ≠ 0 := partner_diagonalGauge_coordinate_ne_zero θ y hθ hθhi hq
  have hu : (matrixCoordinates Y').1 = 0 := by
    change ((coordinateEquiv.symm (Y - c • Z)).1) = 0
    rw [map_sub, map_smul]
    change (matrixCoordinates Y).1 - c * (matrixCoordinates Z).1 = 0
    dsimp [c]
    rw [div_mul_cancel₀ _ hz, sub_self]
  have ht : Matrix.trace ((Y' : Matrix2) * (SU2Characters.partner θ y hq : Matrix2)) = 0 := by
    change Matrix.trace (((Y : Matrix2) - c • (Z : Matrix2)) *
      (SU2Characters.partner θ y hq : Matrix2)) = 0
    rw [sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, htrace]
    have hZ : Matrix.trace ((Z : Matrix2) * (SU2Characters.partner θ y hq : Matrix2)) = 0 :=
      adjointDifference_trace_constraint (SU2Characters.partner θ y hq) diagonalLie
    rw [hZ, smul_zero, sub_self]
  have he := trace_coordinate_partner θ y (matrixCoordinates Y')
  rw [coordinateMatrix_matrixCoordinates] at he
  have hr : (-2 * Real.sin θ) *
      (SU2Characters.coordinate θ y * (matrixCoordinates Y').1 +
        SU2Characters.radius θ y * (matrixCoordinates Y').2.re) = 0 := by
    simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re (he.symm.trans ht)
  rw [hu, mul_zero, zero_add] at hr
  have houter : -2 * Real.sin θ ≠ 0 := mul_ne_zero (by norm_num)
    (ne_of_gt (SU2Characters.sin_pos hθ hθhi))
  have hin := (mul_eq_zero.mp hr).resolve_left houter
  have hre : (matrixCoordinates Y').2.re = 0 :=
    (mul_eq_zero.mp hin).resolve_left (ne_of_gt (SU2Characters.radius_pos hq))
  have hs := su2_pure_transverse Y' hu hre
  refine ⟨c, (matrixCoordinates Y').2.im, ?_⟩
  have hh : Y - c • Z = (matrixCoordinates Y').2.im • transverseLie := hs
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

end KnotHolonomy.Dots.Development.RepresentationDeformation
