import P037ExactBandFrameCore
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

/-- In every genuine original native registered chart on the exact band,
the comparison is the original native X-isometry, once on the coefficient. -/
def incomingBandNativeIsometry (p : UnitS3 × BandOffset w.B.gamma)
    (r : P012IncomingRegisteredChart x d S hS anchor hR hAb
      (incomingOriginalSeam x d n hn S anchor w.B p).val) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  (initialFrame S hS hAb anchor).symm.trans (r.nativeIso x d S hS anchor hR hAb)

theorem incomingBandFrame_native_read (p : UnitS3 × BandOffset w.B.gamma)
    (r : P012IncomingRegisteredChart x d S hS anchor hR hAb
      (incomingOriginalSeam x d n hn S anchor w.B p).val) (v : V S hS hAb anchor) :
    r.fullPhysicalCoordinates x d S hS anchor hR hAb
      (incomingBandFrame x d n S hS hn hAb pos anchor w hR p v) =
      incomingBandNativeIsometry x d n S hS hn hAb anchor w hR p r v := by
  change r.fullPhysicalCoordinates x d S hS anchor hR hAb
      (P012IncomingFullFrame x d S hS anchor hR hAb (NeZero.pos n) pos
        w.B.g w.B.gamma (bandD5 x d n S hn anchor w)
        (incomingOriginalSeam x d n hn S anchor w.B p).val
        (incomingOriginalSeam x d n hn S anchor w.B p).property
        ((initialFrame S hS hAb anchor).symm v)) =
    r.nativeIso x d S hS anchor hR hAb ((initialFrame S hS hAb anchor).symm v)
  exact r.full_frame_native_read x d S hS anchor hR hAb (NeZero.pos n) pos w.B.g w.B.gamma
    (bandD5 x d n S hn anchor w) (incomingOriginalSeam x d n hn S anchor w.B p).property
    ((initialFrame S hS hAb anchor).symm v)

theorem incomingBandFrame_inverse_native_read (p : UnitS3 × BandOffset w.B.gamma)
    (r : P012IncomingRegisteredChart x d S hS anchor hR hAb
      (incomingOriginalSeam x d n hn S anchor w.B p).val) (v : AdjointModel) :
    (incomingBandFrame x d n S hS hn hAb pos anchor w hR p).symm
      ((r.fullPhysicalCoordinates x d S hS anchor hR hAb).symm v) =
      (incomingBandNativeIsometry x d n S hS hn hAb anchor w hR p r).symm v := by
  change initialFrame S hS hAb anchor
      ((P012IncomingFullFrame x d S hS anchor hR hAb (NeZero.pos n) pos
        w.B.g w.B.gamma (bandD5 x d n S hn anchor w)
        (incomingOriginalSeam x d n hn S anchor w.B p).val
        (incomingOriginalSeam x d n hn S anchor w.B p).property).symm
        ((r.fullPhysicalCoordinates x d S hS anchor hR hAb).symm v)) =
    initialFrame S hS hAb anchor ((r.nativeIso x d S hS anchor hR hAb).symm v)
  exact congrArg (initialFrame S hS hAb anchor)
    (r.full_inverse_native_read x d S hS anchor hR hAb (NeZero.pos n) pos w.B.g w.B.gamma
      (bandD5 x d n S hn anchor w) (incomingOriginalSeam x d n hn S anchor w.B p).property v)


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFrames
