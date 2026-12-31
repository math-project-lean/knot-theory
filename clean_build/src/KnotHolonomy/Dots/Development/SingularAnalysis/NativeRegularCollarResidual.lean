import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularGaugeDerivative
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeReferenceCoefficients
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredMetric

/-! Actual collar coefficients on the fixed compatible cover, with the complete
longitudinal covector and every real auxiliary angular residual retained. -/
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

/-- Literal reference-plus-longitudinal equality of the actual source pullback.
The regularity and derivation of this equality are separate, explicit inputs. -/
def NativeCollarNormalForm (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ) : Prop :=
  ∀ x : nativeTubeSourceOpen K, ‖x.1.2‖ < R → ∀ v : TangentSpace sourceModel x,
    nativeTubeMatrixPullback K A x v =
      (-omega * sourceAngularForm (x : Source) (nativeTubeSourceDerivativeEquiv K x v)) • KnotHolonomy.Analysis.SU2AngularConnection.H +
      beta x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1 • KnotHolonomy.Analysis.SU2AngularConnection.H

/-- Actual covering of the source formula multiplies only the angular residue. -/
theorem nativeTubeCoveredMatrix_collar (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ)
    (hcollar : NativeCollarNormalForm K A omega beta R)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R) (v : TangentSpace sourceModel x) :
    nativeTubeCoveredMatrix K n A x v =
      (-(n : ℝ) * omega * thetaForm x.1.2 (nativeTubeSourceDerivativeEquiv K x v).2 +
        beta x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  have hcx : ‖(nativeTubeSourceCover K n x).1.2‖ < R := by
    change ‖coverMap n x.1.2‖ < R
    rwa [coverMap_norm]
  rw [nativeTubeCoveredMatrix_eq_iterated, manifoldPullback_apply,
    hcollar (nativeTubeSourceCover K n x) hcx,
    sourceAngularForm_eq_normalTheta]
  simp only [nativeTubeSourceCover_mfderiv K n x v, tubeSourceCover_mfderiv n x.property.2]
  change (-omega * thetaForm (coverMap n x.1.2)
    (fderiv ℝ (coverMap n) x.1.2 (nativeTubeSourceDerivativeEquiv K x v).2)) • KnotHolonomy.Analysis.SU2AngularConnection.H +
      beta x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1 • KnotHolonomy.Analysis.SU2AngularConnection.H = _
  rw [coverMap_thetaForm n x.property.2, ← add_smul]
  congr 1
  ring

/-- Every real auxiliary holonomy stays on this same fixed integer cover with
its genuine angular residual and the complete longitudinal beta covector. -/
theorem nativeRegularMatrix_collar_residual (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ)
    (hcollar : NativeCollarNormalForm K A omega beta R)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R) (v : TangentSpace sourceModel x) :
    nativeRegularMatrix K n ell A x v =
      (-((n : ℝ) * omega - (ell : ℝ)) * thetaForm x.1.2 (nativeTubeSourceDerivativeEquiv K x v).2 +
        beta x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  rw [nativeRegularMatrix_diagonal_at K n ell A x v _
    (nativeTubeCoveredMatrix_collar K n A omega beta R hcollar x hx v)]
  congr 1
  ring

/-- At the one fixed compatible rational target the full normal singular term
vanishes exactly; the actual longitude covector remains. -/
theorem nativeRegularMatrix_collar_compatible (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (q : ℝ)
    (hcompat : (n : ℝ) * q = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ)
    (hcollar : NativeCollarNormalForm K A q beta R)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R) (v : TangentSpace sourceModel x) :
    nativeRegularMatrix K n ell A x v =
      beta x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1 • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  rw [nativeRegularMatrix_collar_residual K n ell A q beta R hcollar x hx v,
    hcompat, sub_self, neg_zero, zero_mul, zero_add]

/-- The auxiliary residual relative to that same compatible target, with no
requirement that the auxiliary real holonomy itself be compatible. -/
theorem nativeRegularMatrix_collar_auxiliary (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (q omega : ℝ)
    (hcompat : (n : ℝ) * q = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ)
    (hcollar : NativeCollarNormalForm K A omega beta R)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R) (v : TangentSpace sourceModel x) :
    nativeRegularMatrix K n ell A x v =
      (-(n : ℝ) * (omega-q) * thetaForm x.1.2 (nativeTubeSourceDerivativeEquiv K x v).2 +
        beta x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  rw [nativeRegularMatrix_collar_residual K n ell A omega beta R hcollar x hx v, ← hcompat]
  congr 1
  ring

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
