import P037SourceChartFrame
import P037OutgoingSourceBoundaryOrientation
import P037BandFieldBase

/-! Original outgoing SOURCE orientation in its unchanged full-native
cylinder chart. The accepted negative physical normal-first GC01 sign is
composed with the one time-slot permutation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037MetricGluing P037ActualNative P037ProductCalibration P037BandFields P037SourceOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

theorem outgoingChartTangent_orientation
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4) (hz : z∈(outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    outgoingCylinderSign x d n hn ia z = nativeScalarOrientationSign
      (orientationForm S.completion (outgoingSourcePoint x d n S p)
        (fun j => outgoingChartTangent x d n hn S p ia z (nativeBasis j))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hbu : (outgoingFixedBoundaryChart x d n hn ia.1).symm (originalProductCoordinates z).1 = p.1.val :=
    congrArg Prod.fst hb
  have htarget : (originalProductCoordinates z).1∈(outgoingFixedBoundaryChart x d n hn ia.1).target := hz.2.1
  have hcal := outgoing_boundary_physical_calibration x d n hn p.1 ia.1 (originalProductCoordinates z).1 htarget hbu
  have ho := outgoing_timeLast_calibrated S.completion (outgoingPhysicalParameter x d n p)
    (fun j => outgoingPhysicalChartSpatial x d n hn p.1 ia z (Pi.basisFun ℝ (Fin 3) j))
    (outgoingCylinderSign x d n hn ia z) hcal
  apply nativeSign_eq_of_calibrated_positive _ _ (outgoingCylinder_square x d n hn ia z)
  change 0 < outgoingCylinderSign x d n hn ia z * orientationForm S.completion (outgoingSourcePoint x d n S p)
    (fun j => outgoingChartTangent x d n hn S p ia z (EuclideanSpace.basisFun (Fin 4) ℝ j))
  rw [outgoingChartTangent_actual_frame x d n hn S p ia z hz]
  exact ho

#print axioms outgoingChartTangent_orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
