import KnotHolonomy.ContractRevision20261021.ActualSolutionASD
import KnotHolonomy.ContractRevision20261020.NativeCurvatureMetricBounds

/-!
Source candidate. The original physical curvature estimate is a pointwise
scalar estimate, so it transfers to the E21 Borel coefficients of the SAME
actual tensors. The vector measurability and global L4 suppliers are separate.
No conclusion about global integrability follows just from this estimate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

/-- Equality of scalar intrinsic norms, without any old vector Lp assertion. -/
theorem nativeTensorCoefficient_norm_eq_original {p : ℕ}
    (T : ASDAdjoint.CovariantTensor E p) (q : ASDGeometry.Complement G) :
    ‖nativeTensorCoefficient E J g T q‖ =
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient
        E J g T q‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original
    ASDAdjoint.AdjointModel g
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T q

theorem actualWeakCurvature_newCoefficient_sq_bound
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    ‖nativeTensorCoefficient E J g
      (fun p => (actualWeakCurvature E a da Fref p).toContinuousMultilinearMap) q‖ ^ 2 ≤
      4 * ‖nativeTensorCoefficient E J g
        (fun p => (Fref p).toContinuousMultilinearMap) q‖ ^ 2 +
      8 * ‖nativeTensorCoefficient E J g da q‖ ^ 2 +
      16 * ‖nativeTensorCoefficient E J g a q‖ ^ 4 := by
  simp only [nativeTensorCoefficient_norm_eq_original]
  exact KnotHolonomy.ContractRevision20261020.NativeCurvatureMetricBounds.actualWeakCurvature_nativeCoefficient_sq_bound
    E J g a da Fref q

variable {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

/-- All three terms refer to the reference curvature and adjacent tensors of
one fixed solution's already constructed canonical weak family. -/
theorem actualCurvature_newCoefficient_sq_bound
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) :
    ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (actualCurvature S hS u p).toContinuousMultilinearMap) q‖ ^ 2 ≤
      4 * ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun p => (referenceCurvature S u p).toContinuousMultilinearMap) q‖ ^ 2 +
      8 * ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (canonicalDerivative S hS u.val) q‖ ^ 2 +
      16 * ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (canonicalBackground S hS u.val) q‖ ^ 4 :=
  actualWeakCurvature_newCoefficient_sq_bound S.bundle S.adjoint S.metricData.metric
    (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val)
    (referenceCurvature S u) q

#print axioms nativeTensorCoefficient_norm_eq_original
#print axioms actualWeakCurvature_newCoefficient_sq_bound
#print axioms actualCurvature_newCoefficient_sq_bound
end KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
