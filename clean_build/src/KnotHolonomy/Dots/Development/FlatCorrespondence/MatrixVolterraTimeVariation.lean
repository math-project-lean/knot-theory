import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixVolterraVariation

/-!
# Time equation of the actual coefficient derivative

The actual Banach derivative path satisfies a differentiated integral equation.
The real FTC then proves its genuine within-time derivative. This establishes
precisely the mixed derivative needed by radial flatness cancellation without
assuming an interchange of parameter and time derivatives.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Metric MeasureTheory Filter unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The true coefficient derivative, as a genuine continuous matrix path. -/
def matrixVolterraVariation (B H : MatrixCoefficientPath) : MatrixTimePath :=
  fderiv ℝ matrixVolterraSolution B H

/-- The actual derivative path satisfies its linearized integral equation. -/
theorem matrixVolterraVariation_point (B H : MatrixCoefficientPath) (hB : ‖B‖ < 1) (t : I) :
    matrixVolterraVariation B H t =
      -matrixTimePrimitive (matrixPathApply B (matrixVolterraVariation B H)) t -
       matrixTimePrimitive (matrixPathApply H (matrixVolterraSolution B)) t := by
  have he := matrixVolterraSolution_derivative_equation B hB H
  change matrixVolterraVariation B H - matrixVolterra B (matrixVolterraVariation B H) =
    matrixVolterra H (matrixVolterraSolution B) at he
  have hp := congrArg (fun u : MatrixTimePath => u t) (sub_eq_iff_eq_add.mp he)
  change matrixVolterraVariation B H t =
    -matrixTimePrimitive (matrixPathApply H (matrixVolterraSolution B)) t +
    -matrixTimePrimitive (matrixPathApply B (matrixVolterraVariation B H)) t at hp
  rw [hp]
  abel

/-- The genuine parameter derivative has zero initial value. -/
@[simp] theorem matrixVolterraVariation_initial (B H : MatrixCoefficientPath) (hB : ‖B‖ < 1) :
    matrixVolterraVariation B H 0 = 0 := by
  rw [matrixVolterraVariation_point B H hB, matrixTimePrimitive_zeroTime,
    matrixTimePrimitive_zeroTime, neg_zero, sub_zero]

/-- The actual real extension agrees with the differentiated integral equation. -/
theorem matrixVolterraVariation_extend_eqOn (B H : MatrixCoefficientPath) (hB : ‖B‖ < 1) :
    EqOn (matrixTimeExtend (matrixVolterraVariation B H))
      (fun t : ℝ => -(∫ s in (0 : ℝ)..t,
        matrixTimeExtend (matrixPathApply B (matrixVolterraVariation B H)) s) -
        ∫ s in (0 : ℝ)..t,
          matrixTimeExtend (matrixPathApply H (matrixVolterraSolution B)) s) (Icc (0 : ℝ) 1) := by
  intro t ht
  rw [show t = ((⟨t, ht⟩ : I) : ℝ) from rfl, matrixTimeExtend_coe]
  exact matrixVolterraVariation_point B H hB ⟨t, ht⟩

/-- The true Banach parameter derivative satisfies J'=-BJ-HU, including both
endpoint within-derivatives. This is derived from its actual integral equation. -/
theorem matrixVolterraVariation_hasDerivWithinAt (B H : MatrixCoefficientPath) (hB : ‖B‖ < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (matrixTimeExtend (matrixVolterraVariation B H))
      (-(B (projIcc 0 1 zero_le_one t) (matrixTimeExtend (matrixVolterraVariation B H) t)) -
        H (projIcc 0 1 zero_le_one t) (matrixTimeExtend (matrixVolterraSolution B) t))
      (Icc (0 : ℝ) 1) t := by
  have hd := (matrixTimePrimitive_real_hasDerivAt
    (matrixPathApply B (matrixVolterraVariation B H)) t).neg.sub
    (matrixTimePrimitive_real_hasDerivAt (matrixPathApply H (matrixVolterraSolution B)) t)
  exact hd.hasDerivWithinAt.congr_of_mem (matrixVolterraVariation_extend_eqOn B H hB) ht

end KnotHolonomy.Dots.Development.FlatCorrespondence
