import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverGauge
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverReference
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeNormalCalculus

/-! The literal native source derivative of the compatible killing gauge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm CompatibleCover NormalCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

/-- Actual native derivative with the genuine open-inclusion normal tangent. -/
theorem nativeRegularGauge_mvfderiv (K : Representative) (ell : ℕ)
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    mvfderiv sourceModel (fun y => (nativeRegularGauge K ell y : Matrix2)) x v =
      (-(ell : ℝ) * thetaForm x.1.2 (nativeTubeSourceDerivativeEquiv K x v).2) •
        (KnotHolonomy.Analysis.SU2AngularConnection.H * (nativeRegularGauge K ell x : Matrix2)) := by
  change mvfderiv sourceModel (fun y : nativeTubeSourceOpen K => (killingGauge ell y.1.2 : Matrix2)) x v = _
  rw [nativeTubeNormalFunction_mvfderiv K _ x
    ((killingGauge_contDiffAt ell x.property.2).differentiableAt (by simp)) v,
    killingGauge_fderiv ell x.property.2]
  rfl

/-- The true right logarithmic native derivative retains the negative integer sign. -/
theorem nativeRegularGauge_logDerivative (K : Representative) (ell : ℕ)
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    mvfderiv sourceModel (fun y => (nativeRegularGauge K ell y : Matrix2)) x v *
      (((nativeRegularGauge K ell x)⁻¹ : SU2) : Matrix2) =
      (-(ell : ℝ) * thetaForm x.1.2 (nativeTubeSourceDerivativeEquiv K x v).2) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  change mvfderiv sourceModel (fun y : nativeTubeSourceOpen K => (killingGauge ell y.1.2 : Matrix2)) x v *
    (((killingGauge ell x.1.2)⁻¹ : SU2) : Matrix2) = _
  rw [nativeTubeNormalFunction_mvfderiv K _ x
    ((killingGauge_contDiffAt ell x.property.2).differentiableAt (by simp)) v]
  exact killingGauge_logDerivative ell x.property.2 _

/-- Exact transformed diagonal coefficient of the actual covered original A.
No compatibility or longitudinal coefficient is silently discarded. -/
theorem nativeRegularMatrix_diagonal_at (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) (c : ℝ)
    (hC : nativeTubeCoveredMatrix K n A x v = c • KnotHolonomy.Analysis.SU2AngularConnection.H) :
    nativeRegularMatrix K n ell A x v =
      (c + (ell : ℝ) * thetaForm x.1.2 (nativeTubeSourceDerivativeEquiv K x v).2) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  rw [nativeRegularMatrix, manifoldGaugeTransform_apply, hC,
    Matrix.mul_smul, Matrix.smul_mul, nativeRegularGauge_logDerivative]
  change c • ((killingGauge ell x.1.2 : Matrix2) * KnotHolonomy.Analysis.SU2AngularConnection.H *
    (((killingGauge ell x.1.2)⁻¹ : SU2) : Matrix2)) - _ = _
  rw [killingGauge_conjugates_H, ← sub_smul]
  congr 1
  ring

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
