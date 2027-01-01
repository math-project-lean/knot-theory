import P037PostedBandValue
import P037FullOriginalCapCenters

/-! Exact incidence of a full-native matching-band chart point with its
original cap center. No regular-locus restriction or supplied cap field. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullBandIncidence
open P037BandCoordinates P037BandMaps P037BandPoints P037FullOriginalCapCenters
open P037OutgoingOriginalCap P037NativeAtlas
open P037ProductCalibration P037ActualNative
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

theorem incoming_chart_inverse_at_parameter (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z∈(incomingTransition x d n hn S anchor B ia).source)
    (p : UnitS3 × BandOffset B.gamma)
    (hp : (incomingCylinderChartE4 (ia.1,-ia.2)).symm
      (incomingTransition x d n hn S anchor B ia z) = (p.1,2+p.2.val)) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (incomingActualChart x d n hn S anchor B ia).symm z =
      incomingCapPoint x d n hn S anchor B p := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  let e := incomingCapCylinder x d n hn S anchor B
  have hz' : (incomingActualChart x d n hn S anchor B ia).symm z∈e.source := by
    rw [incomingCapCylinder_source]
    exact incomingActualChart_inverse_in_band x d n hn S anchor B ia z hz
  have hp' : incomingCapPoint x d n hn S anchor B p∈e.source := by
    rw [incomingCapCylinder_source]
    exact ⟨p,rfl⟩
  have he := (incomingCapCylinder_chart_value x d n hn S anchor B ia z hz).trans
    (hp.trans (incomingCapCylinder_value x d n hn S anchor B p).symm)
  exact (e.left_inv hz').symm.trans ((congrArg e.symm he).trans (e.left_inv hp'))

theorem outgoing_chart_inverse_at_parameter (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z∈(outgoingTransition x d n hn S anchor B ia).source)
    (p : OutgoingBoundary x d n × BandOffset B.gamma)
    (hp : (outgoingCylinderChartE4 x d n hn (ia.1,-ia.2)).symm
      (outgoingTransition x d n hn S anchor B ia z) = (p.1,2+p.2.val)) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS (.inr ia)).symm z =
      outgoingCapPoint x d n hn S anchor B p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let e := outgoingCapCylinder x d n hn S anchor B hS
  have hz' : (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS (.inr ia)).symm z∈e.source := by
    rw [outgoingCapCylinder_source]
    exact outgoingActualChart_inverse_in_band x d n hn S anchor B hS ia z hz
  have hp' : outgoingCapPoint x d n hn S anchor B p∈e.source := by
    rw [outgoingCapCylinder_source]
    exact ⟨p,rfl⟩
  have he := (outgoingCapCylinder_chart_value x d n hn S anchor B hS ia z hz).trans
    (hp.trans (outgoingCapCylinder_value x d n hn S anchor B hS p).symm)
  exact (e.left_inv hz').symm.trans ((congrArg e.symm he).trans (e.left_inv hp'))

theorem incoming_center_own_cap (p : UnitS3 × BandOffset B.gamma) :
    P037IncomingAuxiliary.capPoint x d (incomingCenter x d n hn S anchor B p) =
      incomingCapPoint x d n hn S anchor B p :=
  incomingCapPoint_original_cap x d n hn S anchor B p

theorem outgoing_center_accepted_cap (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    (capIndex x d n (outgoingCenter x d n hn S anchor B p)).val =
      outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
        (p.1,bandOutgoingSmallTime x d n hn S anchor B p.2) := rfl

theorem outgoing_center_own_cap (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    leftInclusion (outgoingActualNativeOverlap x d n hn)
      (capIndex x d n (outgoingCenter x d n hn S anchor B p)) =
        outgoingCapPoint x d n hn S anchor B p := by
  have hp := outgoingCapPoint_accepted_cap x d n hn S anchor B p
  rw [←outgoing_center_accepted_cap x d n hn S anchor B p] at hp
  unfold actualOutgoingNativeClosedCoreMap at hp
  rw [dif_pos (capIndex x d n (outgoingCenter x d n hn S anchor B p)).property] at hp
  exact hp

theorem outgoing_normalized_center_own_cap (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
      (.inl (capIndex x d n (outgoingCenter x d n hn S anchor B p)))).symm
        (toRawCoordinates x d n hn S (outgoingCenter x d n hn S anchor B p)
          (normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor B p))) =
            outgoingCapPoint x d n hn S anchor B p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact (normalizedCenter_own_projection x d n hn S anchor B hS _).trans
    (outgoing_center_own_cap x d n hn S anchor B p)

#print axioms incoming_chart_inverse_at_parameter
#print axioms outgoing_chart_inverse_at_parameter
#print axioms incoming_center_own_cap
#print axioms outgoing_center_accepted_cap
#print axioms outgoing_center_own_cap
#print axioms outgoing_normalized_center_own_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullBandIncidence
