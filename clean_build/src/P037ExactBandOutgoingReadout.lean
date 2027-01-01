import P037ExactBandReference
/-! The one restored Q/B witness supplies the actual physical coefficient
comparison on each exact matching band. Only dependent equality transport
changes Q's displayed metric and width to the identical B fields. No new
frame, collar, reference connection, or early geometric witness is selected.
The reduction input remains late. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 30000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFrames
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open Geometry.GG13 Geometry.GG16 Geometry.GG17
open Geometry.GG41Original P012Original Window812 P037SameWitness P037BandPoints
open P026OriginalContext
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapEndFrameSmooth SourceActualTwoCapEndFrame
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hn : 0 < n) (hAb : AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (w : Paired x d n S hn anchor)

variable (hR : ReductionEndCondition S.bundle S.normalReduction)


/-- The actual accepted outgoing registered coefficient isometry at the
same finite residue and selected original D5 point. -/
def outgoingBandNativeIsometry
    {T : TruePhysicalFrameChart x d S hS hAb anchor}
    (R : SelectedOutgoingGG25Match x d n S hS hAb pos anchor
      (originalD20 x d n S anchor) T w.B.g w.B.gamma)
    (q : axisBox T.a R.radius) : V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  fullRealPostingFrame x d S hS hAb anchor T.A (R.coordinate q)


/-- The accepted original pointwise frame equality, with its inferred
original physical fibre kept opaque. -/
def wholeFrame_outgoing_selected
    {T : TruePhysicalFrameChart x d S hS hAb anchor}
    (R : SelectedOutgoingGG25Match x d n S hS hAb pos anchor
      (originalD20 x d n S anchor) T w.B.g w.B.gamma) :=
  GG27WholeOriginalFrame_outgoing_selected x d S hS hAb pos anchor
    (originalD20 x d n S anchor) w.B.g w.B.gamma (bandD5 x d n S hn anchor w) hR R

def wholeFrame_outgoing_eq_actual
    {T : TruePhysicalFrameChart x d S hS hAb anchor}
    (R : SelectedOutgoingGG25Match x d n S hS hAb pos anchor
      (originalD20 x d n S anchor) T w.B.g w.B.gamma)
    (q : axisBox T.a R.radius) :=
  Equiv.ext (wholeFrame_outgoing_selected x d n S hS hn hAb pos anchor w hR R q)

theorem outgoingBandNativeIsometry_read
    {T : TruePhysicalFrameChart x d S hS hAb anchor}
    (R : SelectedOutgoingGG25Match x d n S hS hAb pos anchor
      (originalD20 x d n S anchor) T w.B.g w.B.gamma)
    (q : axisBox T.a R.radius) (v : V S hS hAb anchor) :
    outgoingBandNativeIsometry x d n S hS hn hAb pos anchor w R q v =
      outgoingLocalColumn x d S hS hAb anchor T v (boxPost (R.coordinate q)) := rfl

/-- All original registered forward slots, specialized without changing
or normalizing the physical fibre type. -/
def outgoingBandFrame_native_read
    {T : TruePhysicalFrameChart x d S hS hAb anchor}
    (R : SelectedOutgoingGG25Match x d n S hS hAb pos anchor
      (originalD20 x d n S anchor) T w.B.g w.B.gamma)
    (q : axisBox T.a R.radius) (v : V S hS hAb anchor) :=
  ((congrArg (R.fibreCoordinates q)
    (wholeFrame_outgoing_selected x d n S hS hn hAb pos anchor w hR R q v)).trans
      (R.actual_frame_coordinates q v)).trans
        (outgoingBandNativeIsometry_read x d n S hS hn hAb pos anchor w R q v).symm

def outgoingBandFrame_inverse_native_read
    {T : TruePhysicalFrameChart x d S hS hAb anchor}
    (R : SelectedOutgoingGG25Match x d n S hS hAb pos anchor
      (originalD20 x d n S anchor) T w.B.g w.B.gamma)
    (q : axisBox T.a R.radius) (v : AdjointModel) :=
  (congrArg (fun e => e.symm ((R.fibreCoordinates q).symm v))
    (wholeFrame_outgoing_eq_actual x d n S hS hn hAb pos anchor w hR R q)).trans
      (R.actual_inverse_coordinates q v)

#print axioms outgoingBandFrame_native_read
#print axioms outgoingBandFrame_inverse_native_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFrames
