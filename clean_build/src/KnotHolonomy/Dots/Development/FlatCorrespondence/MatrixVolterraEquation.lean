import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixVolterraOperator

/-!
# The actual chosen Volterra solution satisfies the matrix ODE

The bounded-operator equation yields the literal Bochner integral equation,
identity initial value, and actual within-interval derivative by FTC. No ODE
property or time/parameter derivative exchange is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Metric MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The actual chosen continuous path is a fixed point of the genuine integral map. -/
theorem matrixVolterraSolution_fixed (B : MatrixCoefficientPath) (hB : ‖B‖ < 1) :
    matrixVolterraSolution B = ContinuousMap.const I (1 : Matrix2) +
      matrixVolterra B (matrixVolterraSolution B) := by
  have h := matrixVolterraSolution_equation B hB
  change matrixVolterraSolution B - matrixVolterra B (matrixVolterraSolution B) =
    ContinuousMap.const I (1 : Matrix2) at h
  exact sub_eq_iff_eq_add.mp h

/-- The exact pointwise integral equation, with the fixed fundamental sign. -/
theorem matrixVolterraSolution_point (B : MatrixCoefficientPath) (hB : ‖B‖ < 1) (t : I) :
    matrixVolterraSolution B t = 1 - matrixTimePrimitive (matrixPathApply B (matrixVolterraSolution B)) t := by
  have h := congrArg (fun u : MatrixTimePath => u t) (matrixVolterraSolution_fixed B hB)
  exact h

/-- The actual chosen solution starts at the full matrix identity. -/
@[simp] theorem matrixVolterraSolution_initial (B : MatrixCoefficientPath) (hB : ‖B‖ < 1) :
    matrixVolterraSolution B 0 = 1 := by
  rw [matrixVolterraSolution_point B hB, matrixTimePrimitive_zeroTime, sub_zero]

/-- The real extension equals its literal integral equation on the actual interval. -/
theorem matrixVolterraSolution_extend_eqOn (B : MatrixCoefficientPath) (hB : ‖B‖ < 1) :
    EqOn (matrixTimeExtend (matrixVolterraSolution B))
      (fun t : ℝ => 1 - ∫ s in (0 : ℝ)..t,
        matrixTimeExtend (matrixPathApply B (matrixVolterraSolution B)) s) (Icc (0 : ℝ) 1) := by
  intro t ht
  calc
    matrixTimeExtend (matrixVolterraSolution B) t = matrixVolterraSolution B ⟨t, ht⟩ :=
      matrixTimeExtend_coe (matrixVolterraSolution B) ⟨t, ht⟩
    _ = 1 - matrixTimePrimitive (matrixPathApply B (matrixVolterraSolution B)) ⟨t, ht⟩ :=
      matrixVolterraSolution_point B hB ⟨t, ht⟩
    _ = _ := rfl

/-- Genuine actual ODE for the chosen continuous solution, including endpoint
within-derivatives. This follows from the real FTC and the actual integral equation. -/
theorem matrixVolterraSolution_hasDerivWithinAt (B : MatrixCoefficientPath) (hB : ‖B‖ < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (matrixTimeExtend (matrixVolterraSolution B))
      (-(B (projIcc 0 1 zero_le_one t) (matrixTimeExtend (matrixVolterraSolution B) t)))
      (Icc (0 : ℝ) 1) t := by
  have h := (hasDerivAt_const t (1 : Matrix2)).sub
    (matrixTimePrimitive_real_hasDerivAt (matrixPathApply B (matrixVolterraSolution B)) t)
  have hd : HasDerivAt
      (fun s : ℝ => 1 - ∫ z in (0 : ℝ)..s,
        matrixTimeExtend (matrixPathApply B (matrixVolterraSolution B)) z)
      (-(B (projIcc 0 1 zero_le_one t) (matrixTimeExtend (matrixVolterraSolution B) t))) t := by
    apply h.congr_deriv
    change 0 - B (projIcc 0 1 zero_le_one t) (matrixTimeExtend (matrixVolterraSolution B) t) = _
    exact zero_sub _
  exact hd.hasDerivWithinAt.congr_of_mem (matrixVolterraSolution_extend_eqOn B hB) ht

end KnotHolonomy.Dots.Development.FlatCorrespondence
