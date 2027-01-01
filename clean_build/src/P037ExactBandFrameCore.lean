import P037ExactBandFrameBase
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
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 200000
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

def outgoingBandFrame (p : OutgoingBoundary x d n × BandOffset w.B.gamma) :
    V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor
      (outgoingOriginalSeam x d n hn S anchor w.B p) :=
  wholeFrame x d n S hS hn hAb pos anchor w hR
    (outgoingWholeOriginalPoint x d n hn S anchor w.B p)

def incomingBandFrame (p : UnitS3 × BandOffset w.B.gamma) :
    V S hS hAb anchor ≃ P012IncomingFullPhysicalFibre x d S hS anchor hR hAb
      (incomingOriginalSeam x d n hn S anchor w.B p).val :=
  wholeFrame x d n S hS hn hAb pos anchor w hR
    (incomingWholeOriginalPoint x d n hn S anchor w.B p)

theorem outgoingBandFrame_original (p : OutgoingBoundary x d n × BandOffset w.B.gamma)
    (v : V S hS hAb anchor) :
    outgoingBandFrame x d n S hS hn hAb pos anchor w hR p v =
      (signedData x d n S hS hAb pos anchor).boundary.frame
        (outgoingOriginalSeam x d n hn S anchor w.B p) v := rfl

theorem outgoingBandFrame_left_inverse (p : OutgoingBoundary x d n × BandOffset w.B.gamma)
    (v : V S hS hAb anchor) :
    (outgoingBandFrame x d n S hS hn hAb pos anchor w hR p).symm
      (outgoingBandFrame x d n S hS hn hAb pos anchor w hR p v) = v :=
  Equiv.symm_apply_apply _ _

theorem outgoingBandFrame_right_inverse (p : OutgoingBoundary x d n × BandOffset w.B.gamma)
    (v : actualFullPhysicalFibre x d S hS hAb anchor
      (outgoingOriginalSeam x d n hn S anchor w.B p)) :
    outgoingBandFrame x d n S hS hn hAb pos anchor w hR p
      ((outgoingBandFrame x d n S hS hn hAb pos anchor w hR p).symm v) = v :=
  Equiv.apply_symm_apply _ _

theorem incomingBandFrame_left_inverse (p : UnitS3 × BandOffset w.B.gamma)
    (v : V S hS hAb anchor) :
    (incomingBandFrame x d n S hS hn hAb pos anchor w hR p).symm
      (incomingBandFrame x d n S hS hn hAb pos anchor w hR p v) = v :=
  Equiv.symm_apply_apply _ _

theorem incomingBandFrame_right_inverse (p : UnitS3 × BandOffset w.B.gamma)
    (v : P012IncomingFullPhysicalFibre x d S hS anchor hR hAb
      (incomingOriginalSeam x d n hn S anchor w.B p).val) :
    incomingBandFrame x d n S hS hn hAb pos anchor w hR p
      ((incomingBandFrame x d n S hS hn hAb pos anchor w hR p).symm v) = v :=
  Equiv.apply_symm_apply _ _

theorem incomingBandFrame_physical_metric (p : UnitS3 × BandOffset w.B.gamma)
    (v v' : V S hS hAb anchor) :
    P012IncomingFullPhysicalInner x d S hS anchor hR hAb
      (incomingOriginalSeam x d n hn S anchor w.B p).val
      (incomingBandFrame x d n S hS hn hAb pos anchor w hR p v)
      (incomingBandFrame x d n S hS hn hAb pos anchor w hR p v') = inner ℝ v v' :=
  GG27WholeOriginalFrame_incoming_physical_isometry x d S hS hAb pos anchor
    (originalD20 x d n S anchor) w.B.g w.B.gamma (bandD5 x d n S hn anchor w) hR
    (incomingOriginalSeam x d n hn S anchor w.B p) v v'


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFrames
