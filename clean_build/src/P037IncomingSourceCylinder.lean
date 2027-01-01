import P037IncomingSourceOrientation
import P037PhysicalSourcePackets
import P037AuxiliaryBandFields

/-! Genuine original physical SOURCE scalar, source one-form, and hodgeAt-SD2
copy into the same incoming cylinder and its own auxiliary cap. The literal
old physical frame and both actual base tangent slots are composed; no
product-coordinate self-duality is substituted for the SOURCE predicate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037Matching P037Hodge P037BandFields P037BandPoints P037BandCoordinates P037SameWitness
open P037ActualNative P037OriginalFlat P037ProductCalibration
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
  (hAb : AbelianBoundary S) (anchor : Circle) [NeZero n]
  (w : Paired x d n S hn anchor) (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "F" => InitialFibre x d S hS hAb anchor

/-- The exact original physical SOURCE-to-cylinder equivalence. Geometry
has already proved its metric and orientation inputs. -/
def incomingPhysicalSourceToCylinder (y : Complement unknotRepresentative) (s : BandOffset w.B.gamma)
    (ia : IncomingChartIndex × ℝ) (z : E4) (hz : z∈(incomingCylinderChartE4 ia).target)
    (hb : (incomingCylinderChartE4 ia).symm z = (y.val,2+s.val))  := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := incomingRegularBandParameter x d n S hn anchor w y s
  let T := incomingChartTangentEquiv x d n hn S hS p (bandPositiveTime_gt_one x d n S hn anchor w s) ia z hz hb
  let J := (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y s).symm
  exact originalCalibratedScalarOneSD S.completion S.metricData.metric (incomingSourcePoint x d n S p)
    nativeBasis T J ((P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z)
      (incomingCylinderSign ia z)
      (incomingChartTangent_metric x d n hn S hS p
        (bandPositiveTime_gt_one x d n S hn anchor w s) ia z hb)
      (incomingChartTangent_orientation x d n S p ia z hz hb)

#print axioms incomingPhysicalSourceToCylinder

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
