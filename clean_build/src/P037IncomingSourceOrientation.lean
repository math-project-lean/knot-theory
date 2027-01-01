import P037SourceChartFrame
import P037IncomingBoundaryCoverOrientation
import P037BandFieldBase

/-! The incoming original SOURCE orientation is the original full-native
cylinder calibration. The n-fold physical boundary map contributes its
proved positive degree n; raw-time stays unchanged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41IncomingMeasure
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037MetricGluing P037ActualNative P037ProductCalibration P037BandFields
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]

theorem incomingPhysicalChartSpatial_volume
    (y : Complement unknotRepresentative) (ia : IncomingChartIndex × ℝ) (z : E4)
    (hb : (incomingFixedBoundaryChart ia.1).symm (originalProductCoordinates z).1 = y.val) :
    incomingBoundaryOrientation (incomingNativeBoundaryMap n y).val
      (fun j => incomingPhysicalChartSpatial n y ia z (Pi.basisFun ℝ (Fin 3) j)) =
      (n:ℝ) * incomingFixedOrientationCoefficient ia.1 (originalProductCoordinates z).1 := by
  have h := incomingBoundaryCover_original_volume n y (unknotNormalReadout_complement_ne_zero y)
    (fun j => incomingFixedBoundaryTangent ia.1 (originalProductCoordinates z).1 (Pi.basisFun ℝ (Fin 3) j))
  change _ = (n:ℝ) * incomingBoundaryOrientation y.val
    (fun j => incomingFixedBoundaryTangent ia.1 (originalProductCoordinates z).1 (Pi.basisFun ℝ (Fin 3) j)) at h
  rw [←hb] at h
  exact h

theorem incomingChartTangent_orientation
    (p : Complement unknotRepresentative × Completion.PositiveTime)
    (ia : IncomingChartIndex × ℝ) (z : E4) (hz : z∈(incomingCylinderChartE4 ia).target)
    (hb : (incomingCylinderChartE4 ia).symm z = (p.1.val,p.2.val)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    incomingCylinderSign ia z = nativeScalarOrientationSign
      (orientationForm S.completion (incomingSourcePoint x d n S p)
        (fun j => incomingChartTangent x d n S p ia z (nativeBasis j))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hbu : (incomingFixedBoundaryChart ia.1).symm (originalProductCoordinates z).1 = p.1.val :=
    congrArg Prod.fst hb
  have htarget : (originalProductCoordinates z).1∈(incomingFixedBoundaryChart ia.1).target := hz.2.1
  have hp := incomingFixedPositiveFrame_positive ia.1 (originalProductCoordinates z).1 htarget
  rw [incomingFixedPositiveFrame_volume] at hp
  have hvol := incomingPhysicalChartSpatial_volume n p.1 ia z hbu
  have hv : 0 < incomingCylinderSign ia z * incomingBoundaryOrientation (incomingNativeBoundaryMap n p.1).val
      (fun j => incomingPhysicalChartSpatial n p.1 ia z (Pi.basisFun ℝ (Fin 3) j)) := by
    rw [hvol]
    change 0 < incomingFixedOrientationSign ia.1 (originalProductCoordinates z).1 *
      ((n:ℝ)*incomingFixedOrientationCoefficient ia.1 (originalProductCoordinates z).1)
    have hnR : (0:ℝ)<n := Nat.cast_pos.mpr (NeZero.pos n)
    nlinarith
  have ho := incoming_timeLast_calibrated S.completion (incomingPhysicalParameter n p)
    (fun j => incomingPhysicalChartSpatial n p.1 ia z (Pi.basisFun ℝ (Fin 3) j))
    (incomingCylinderSign ia z) hv
  apply nativeSign_eq_of_calibrated_positive _ _ (incomingCylinder_square ia z)
  change 0 < incomingCylinderSign ia z * orientationForm S.completion (incomingSourcePoint x d n S p)
    (fun j => incomingChartTangent x d n S p ia z (EuclideanSpace.basisFun (Fin 4) ℝ j))
  rw [incomingChartTangent_actual_frame x d n S p ia z hz]
  exact ho

#print axioms incomingPhysicalChartSpatial_volume
#print axioms incomingChartTangent_orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
