import P053E29RawOriginalNativePhysicalCore
import KnotHolonomy.ContractRevision20261021.CoreApproximation

/-! The original native tangent correction is the literal Levi-Civita
correction used by the old physical Sobolev jet.  The equality is proved
from the same metric matrix and its actual derivatives. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalJetConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The native regular-chart Gram matrix is exactly the old physical one. -/
theorem regular_metric_matrix (q : ASDGeometry.Complement S.completion)
    (x : Model 4) :
    nativeCoordinateGram (originalNativeMetric S hS) (Sum.inr q) x =
      CovariantSobolev.chartMetric S.metricData.metric q x := by
  ext i j
  change originalPreferredChartTensor S q x
    ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
    ((EuclideanSpace.basisFun (Fin 4) ℝ) j) = _
  rw [originalPreferredChartTensor_basis]
  rfl

/-- This compares the actual derivative formulas, including all three
metric derivative terms and the inverse of the same Gram matrix. -/
theorem regular_christoffel_symbol (q : ASDGeometry.Complement S.completion)
    (x : Model 4) (out i j : Fin 4) :
    metricChristoffelSymbol (originalNativeMetric S hS) (Sum.inr q) x out i j =
      CovariantSobolev.christoffel S.metricData.metric q x out i j := by
  unfold metricChristoffelSymbol CovariantSobolev.christoffel
  simp only [regular_metric_matrix, nativeCoordinateBasis]
  rfl

/-- The native correction on every coordinate basis vector is the original
Levi-Civita coefficient vector. -/
theorem regular_christoffel_basis (q : ASDGeometry.Complement S.completion)
    (x : Model 4) (i j : Fin 4) :
    (originalNativeConnection S hS).christoffel (Sum.inr q) x
      ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
      ((EuclideanSpace.basisFun (Fin 4) ℝ) j) =
      ∑ out : Fin 4, CovariantSobolev.christoffel S.metricData.metric q x out i j •
        ((EuclideanSpace.basisFun (Fin 4) ℝ) out) := by
  change metricChristoffel (originalNativeMetric S hS) (Sum.inr q) x
    (nativeCoordinateBasis i) (nativeCoordinateBasis j) = _
  rw [metricChristoffel_basis]
  simp only [regular_christoffel_symbol, nativeCoordinateBasis]
  rfl

/-- The actual regular projection derivative sends the same coordinate
basis to the physical chart frame used by old `jetAt`. -/
theorem regular_tangent_basis (q : ASDGeometry.Complement S.completion)
    (x : Model 4) (i : Fin 4) :
    originalPreferredChartTangentMap S q x ((EuclideanSpace.basisFun (Fin 4) ℝ) i) =
      chartFrame q x i := by
  rfl

/-- After the actual projection derivative, the native tangent correction
is the same physical Levi-Civita derivative of fixed coordinate fields. -/
theorem regular_christoffel_physical (q : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ (extChartAt (𝓡 4) q).target) (i j : Fin 4) :
    originalPreferredChartTangentMap S q x
      ((originalNativeConnection S hS).christoffel (Sum.inr q) x
        ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
        ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) =
      CovariantSobolev.leviCivitaFormula S.metricData.metric
        (nativeFixedChartField q j) (nativeFixedChartField q i)
        ((extChartAt (𝓡 4) q).symm x) := by
  rw [regular_christoffel_basis]
  simp only [map_sum, map_smul, regular_tangent_basis]
  exact (nativeLeviCivita_fixedChartFields S.metricData.metric q x hx i j).symm

#print axioms regular_metric_matrix
#print axioms regular_christoffel_symbol
#print axioms regular_christoffel_basis
#print axioms regular_tangent_basis
#print axioms regular_christoffel_physical
end KnotHolonomy.P036OriginalJetConnection
