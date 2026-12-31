import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverCoefficients
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverGaugeDerivative
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertGauge

/-! Genuine full-SU2 gauge covariance on the actual punctured covered tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm CompatibleCover
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

/-- The actual integer killing gauge on the genuine punctured open source. -/
def nativeRegularGauge (K : Representative) (ell : ℕ) (x : nativeTubeSourceOpen K) : SU2 :=
  killingGauge ell x.1.2

/-- Matrix-valued gauge smoothness is genuine and confined to the punctured source. -/
theorem nativeRegularGauge_contMDiff (K : Representative) (ell : ℕ) :
    ContMDiff sourceModel 𝓘(ℝ, Matrix2) ∞ (fun x => (nativeRegularGauge K ell x : Matrix2)) := by
  intro x
  exact ((killingGauge_contDiffAt ell x.property.2).contMDiffAt.comp x.1
    contMDiffAt_snd).comp x contMDiff_subtype_val.contMDiffAt

/-- The literal native transformed covered original matrix connection. -/
def nativeRegularMatrix (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) :
    TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K) :=
  manifoldGaugeTransform sourceModel (nativeTubeCoveredMatrix K n A) (nativeRegularGauge K ell)

theorem nativeRegularMatrix_su2 (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    nativeRegularMatrix K n ell A x v ∈ su2 :=
  manifoldGaugeTransform_mem_su2 sourceModel _ _ x v
    (nativeTubeCoveredMatrix_su2 K n A hA x v)
    ((nativeRegularGauge_contMDiff K ell).mdifferentiable (by simp) x)

/-- Actual native covariant derivative intertwining, with real differentiability supplied. -/
theorem nativeRegularMatrix_covariance (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) f x)
    (v : TangentSpace sourceModel x) :
    hilbertNativeAdjointConnection sourceModel (nativeRegularMatrix K n ell A)
      (nativeRegularMatrix_su2 K n ell A hA)
      (fun y => gaugeIsometry (nativeRegularGauge K ell y) (f y)) x v =
      gaugeIsometry (nativeRegularGauge K ell x)
        (hilbertNativeAdjointConnection sourceModel (nativeTubeCoveredMatrix K n A)
          (nativeTubeCoveredMatrix_su2 K n A hA) f x v) :=
  hilbertNativeAdjointConnection_gauge_covariance sourceModel _ _ _
    ((nativeRegularGauge_contMDiff K ell).mdifferentiable (by simp)) f x v hf

/-- Every actual covered scalar/covector coefficient is genuinely smooth on the source. -/
theorem coveredExtendedCoefficients_component_contMDiff (K : Representative) (n : ℕ)
    (u : SmoothExtended K) (i : Fin 4) :
    ContMDiff sourceModel 𝓘(ℝ, HilbertSU2) ∞
      (fun x => coveredExtendedCoefficients K n (smoothNativeField K u) x i) := by
  fin_cases i
  · exact ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp u.1.contMDiff).comp
      (nativeTubeCoveredParam_contMDiff K n)
  · exact nativeTubeCoveredCartesianCoefficient_contMDiff K n u.2 0
  · exact nativeTubeCoveredCartesianCoefficient_contMDiff K n u.2 1
  · exact nativeTubeCoveredCartesianCoefficient_contMDiff K n u.2 2

/-- Actual coefficient smoothness survives the proved variable full-SU2 action. -/
theorem regularCoverCoefficients_component_contMDiff (K : Representative) (n ell : ℕ)
    (u : SmoothExtended K) (i : Fin 4) :
    ContMDiff sourceModel 𝓘(ℝ, HilbertSU2) ∞
      (fun x => regularCoverCoefficients K n ell (smoothNativeField K u) x i) :=
  hilbertGauge_contMDiff sourceModel (nativeRegularGauge K ell) _
    (nativeRegularGauge_contMDiff K ell) (coveredExtendedCoefficients_component_contMDiff K n u i)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
