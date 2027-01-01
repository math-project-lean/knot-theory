import I07NativeCovariantCoefficients

/-!
Same-I06 coefficient transport for the constructed native covariant
contraction. Every coefficient below is computed from the actual metric,
connection, original supplied I06 frames and metric density. The weight is
pulled back by the SAME uniformizer projection.

This is a native-data application. Identifying these native geometric data
with the separate ASDSetup.Raw source operator is an additional obligation;
no such equality is assumed as a structure field or a theorem hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07NativeI06Coefficients
open I07FirstOrderTransport NativeFiniteJets

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
  (D : I06Data A V B H g) (C : LocalConnectionCoefficients A V)

def weightOnChart (w : M → ℝ) (i : A.Chart) (x : A.Model) : ℝ :=
  w (A.projection i x)

/-- Principal maps with the original source and target ranks kept separate. -/
def leading (w : M → ℝ) (i : A.Chart) (j : Fin A.dimension) (x : A.Model) :
    I07I06FibreMaps.TargetCoordinates D i →L[ℝ] I07I06FibreMaps.SourceCoordinates D i :=
  I07FirstOrderTransport.leading
    (weightedOutput (weightOnChart w i) (I07I06FibreMaps.source D i))
    (I07NativeCovariantCoefficients.leading B g i)
    (weightedInverseInput (weightOnChart w i) (I07I06FibreMaps.targetInverse D i)) j x

/-- Complete lower term, including differentiation of the actual inverse
target frame, actual square-root density, and the original pulled-back weight. -/
def zeroOrder (w : M → ℝ) (i : A.Chart) (x : A.Model) :
    I07I06FibreMaps.TargetCoordinates D i →L[ℝ] I07I06FibreMaps.SourceCoordinates D i :=
  I07FirstOrderTransport.zeroOrder
    (weightedOutput (weightOnChart w i) (I07I06FibreMaps.source D i))
    (I07NativeCovariantCoefficients.leading B g i) (I07NativeCovariantCoefficients.lower B C g i)
    (weightedInverseInput (weightOnChart w i) (I07I06FibreMaps.targetInverse D i)) x

/-- Direct target-to-source native contraction, before coefficient collection. -/
def localizedNativeContraction (w : M → ℝ) (i : A.Chart)
    (u : A.Model → I07I06FibreMaps.TargetCoordinates D i) (x : A.Model) :
    I07I06FibreMaps.SourceCoordinates D i :=
  I07I06FibreMaps.source D i x
    (weightOnChart w i x • I07NativeCovariantCoefficients.nativeContraction B C g i
      (fun y => (weightOnChart w i y)⁻¹ • I07I06FibreMaps.targetInverse D i y (u y)) x)

theorem localizedNativeContraction_eq_coefficients
    (w : M → ℝ) (i : A.Chart) (u : A.Model → I07I06FibreMaps.TargetCoordinates D i)
    (x : A.Model) (hw : DifferentiableAt ℝ (weightOnChart w i) x)
    (hwne : weightOnChart w i x ≠ 0)
    (hR : DifferentiableAt ℝ (I07I06FibreMaps.targetInverse D i) x)
    (hu : DifferentiableAt ℝ u x) :
    localizedNativeContraction D C w i u x =
      differential (leading D w i) (zeroOrder D C w i) u x := by
  have hinput : DifferentiableAt ℝ
      (fun y => (weightOnChart w i y)⁻¹ • I07I06FibreMaps.targetInverse D i y (u y)) x :=
    (hw.inv hwne).smul (hR.clm_apply hu)
  unfold localizedNativeContraction
  rw [I07NativeCovariantCoefficients.nativeContraction_eq_differential B C g i _ x hinput]
  exact weighted_differential_localization (weightOnChart w i) (I07I06FibreMaps.source D i)
    (I07NativeCovariantCoefficients.leading B g i) (I07NativeCovariantCoefficients.lower B C g i) (I07I06FibreMaps.targetInverse D i)
    u x hw hwne hR hu

/-- The original weight cancels only in the leading term. -/
theorem leading_on_chart (w : M → ℝ) (i : A.Chart) (j : Fin A.dimension)
    (x : A.domain i) (hw : weightOnChart w i x ≠ 0) :
    leading D w i j x =
      (I07I06FibreMaps.sourceAt D i x).comp
        ((I07NativeCovariantCoefficients.leading B g i j x).comp (I07I06FibreMaps.targetInverseAt D i x)) := by
  unfold leading
  rw [weighted_leading_eq _ _ _ _ j x hw]
  simp only [I07FirstOrderTransport.leading,
    I07I06FibreMaps.source_on_chart, I07I06FibreMaps.targetInverse_on_chart]

theorem zeroOrder_readback (w : M → ℝ) (i : A.Chart) (x : A.Model) :
    zeroOrder D C w i x =
      (weightedOutput (weightOnChart w i) (I07I06FibreMaps.source D i) x).comp
        ((I07NativeCovariantCoefficients.lower B C g i x).comp
            (weightedInverseInput (weightOnChart w i) (I07I06FibreMaps.targetInverse D i) x) +
          ∑ j, (I07NativeCovariantCoefficients.leading B g i j x).comp
            (fderiv ℝ (weightedInverseInput (weightOnChart w i)
              (I07I06FibreMaps.targetInverse D i)) x (EuclideanSpace.single j 1))) := rfl

/-- Rectangular real matrices; no equality of source and target ranks is used. -/
def leadingMatrix (w : M → ℝ) (i : A.Chart) (j : Fin A.dimension) (x : A.Model) :
    Matrix (Fin (D.sourceDimension i)) (Fin (D.targetDimension i)) ℝ :=
  fun a b => leading D w i j x (EuclideanSpace.single b 1) a

def zeroOrderMatrix (w : M → ℝ) (i : A.Chart) (x : A.Model) :
    Matrix (Fin (D.sourceDimension i)) (Fin (D.targetDimension i)) ℝ :=
  fun a b => zeroOrder D C w i x (EuclideanSpace.single b 1) a

theorem leadingMatrix_readback (w : M → ℝ) (i : A.Chart)
    (j : Fin A.dimension) (x : A.domain i) (hw : weightOnChart w i x ≠ 0)
    (a : Fin (D.sourceDimension i)) (b : Fin (D.targetDimension i)) :
    leadingMatrix D w i j x a b =
      I07I06FibreMaps.sourceAt D i x
        (I07NativeCovariantCoefficients.leading B g i j x (I07I06FibreMaps.targetInverseAt D i x
          (EuclideanSpace.single b 1))) a := by
  unfold leadingMatrix
  rw [leading_on_chart D w i j x hw]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07NativeI06Coefficients
