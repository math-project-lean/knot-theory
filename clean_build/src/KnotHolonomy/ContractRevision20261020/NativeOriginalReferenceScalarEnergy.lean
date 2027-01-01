import KnotHolonomy.ContractRevision20261020.NativeAdjointScalarEnergy
import KnotHolonomy.ContractRevision20261020.NativeMetricLocalFiniteness
import KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureTensor
import KnotHolonomy.ContractRevision20261020.NativeOriginalSolutionCurvature

/-! The SAME original recovered reference curvature has continuous scalar
energy and finite energy on every actual ordinary compact subset. The
original Cartan representation supplies its smoothness, and the original
metric volume law supplies local finiteness. Axis neighborhoods and the
noncompact tails are handled by the separate genuine geometric estimates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261020.NativeOriginalReferenceScalarEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeOriginalSolutionCurvature NativeReferenceCurvatureSmoothness
open NativeAdjointScalarEnergy NativeMetricVolume
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ)
local instance nativeOriginalReferenceScalarMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeOriginalReferenceScalarBorel :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem referenceCurvature_scalarEnergy_continuous
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    Continuous (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (referenceCurvature E J atlas g μ Aref Dref m u p).toContinuousMultilinearMap)
      q‖^2) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact actualAdjointEnergy_continuous E J g ASDDomains.coefficientBasis _
    (originalReferenceCurvature_smoothTensor E J Aref Dref _
      (referenceCurvature_represents E J atlas g μ Aref Dref m u))

theorem referenceCurvature_scalarEnergy_locallyIntegrable
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    LocallyIntegrable (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (referenceCurvature E J atlas g μ Aref Dref m u p).toContinuousMultilinearMap)
      q‖^2) μ :=
  actualMetricVolume_continuous_locallyIntegrable G g μ hμ _
    (referenceCurvature_scalarEnergy_continuous E J atlas g μ Aref Dref m u)

theorem referenceCurvature_scalarEnergy_integrable_compact
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (Q : Set (ASDGeometry.Complement G)) (hQ : IsCompact Q) :
    Integrable (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (referenceCurvature E J atlas g μ Aref Dref m u p).toContinuousMultilinearMap)
      q‖^2) (μ.restrict Q) :=
  (referenceCurvature_scalarEnergy_locallyIntegrable E J atlas g μ Aref Dref m hμ u).integrableOn_isCompact hQ

end KnotHolonomy.ContractRevision20261020.NativeOriginalReferenceScalarEnergy
