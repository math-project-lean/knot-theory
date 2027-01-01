import P037ExactBandFrameReadout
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

/-- Exact specialization of the restored whole-frame all-tangent law.
The early original D20 and the transported same-Q D5 remain fixed; hR stays
late. Its inferred type retains every original chart, direction and fibre
slot, without normalization of the large dependent physical carrier. -/
def wholeFrame_incoming_all_slots :=
  GG27WholeOriginalFrame_incoming_all_slots x d S hS hAb pos anchor
    (originalD20 x d n S anchor) w.B.g w.B.gamma (bandD5 x d n S hn anchor w) hR

def wholeFrame_outgoing_all_slots
    {T : TruePhysicalFrameChart x d S hS hAb anchor}
    (R : SelectedOutgoingGG25Match x d n S hS hAb pos anchor
      (originalD20 x d n S anchor) T w.B.g w.B.gamma) :=
  GG27WholeOriginalFrame_outgoing_all_slots x d S hS hAb pos anchor
    (originalD20 x d n S anchor) w.B.g w.B.gamma (bandD5 x d n S hn anchor w) hR R

def wholeFrame_outgoing_physical_metric
    {T : TruePhysicalFrameChart x d S hS hAb anchor}
    (R : SelectedOutgoingGG25Match x d n S hS hAb pos anchor
      (originalD20 x d n S anchor) T w.B.g w.B.gamma) :=
  GG27WholeOriginalFrame_outgoing_physical_isometry x d S hS hAb pos anchor
    (originalD20 x d n S anchor) w.B.g w.B.gamma (bandD5 x d n S hn anchor w) hR R

/-- Original through-axis signed naturality, with the actual Cartan/LOWER
GG26 action and the original retained isotropy. -/
def wholeFrame_incoming_signed_action :=
  GG27WholeOriginalFrame_incoming_actual_signed_action x d S hS hAb pos anchor
    (originalD20 x d n S anchor) hR


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFrames
