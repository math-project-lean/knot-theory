import P037OriginalProductMetric
import P037ExactBandFrameBase

/-! Literal original physical SOURCE points and the unchanged original frame
on the two exact matching bands. The incoming regular frame includes the
original n-fold boundary projection, and hR remains late. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41 Geometry.GG41Original Geometry.GG26CanonicalFibre
open P037BandPoints P037BandFrames P037OriginalFlat P037SameWitness Window812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open Completion
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261109.SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingBallNative001 SourceActualIncomingBoundaryNative001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]

def bandPositiveTime (s : BandOffset w.B.gamma) : Completion.PositiveTime :=
  capAttachmentShift x d (bandAttachmentTime x d n hn S anchor w.B s)

theorem bandPositiveTime_raw_clock (s : BandOffset w.B.gamma) :
    (bandPositiveTime x d n S hn anchor w s).val = 2+s.val := rfl

theorem bandPositiveTime_gt_one (s : BandOffset w.B.gamma) :
    1 < (bandPositiveTime x d n S hn anchor w s).val := by
  rw [bandPositiveTime_raw_clock]
  have h := (BandOffset_bounds w.B.gamma w.B.gamma_pos s).1
  linarith

def incomingRegularBandParameter (y : Complement unknotRepresentative) (s : BandOffset w.B.gamma) :
    Complement unknotRepresentative × Completion.PositiveTime :=
  (y,bandPositiveTime x d n S hn anchor w s)

theorem incomingRegularBandSeam_normal (y : Complement unknotRepresentative) (s : BandOffset w.B.gamma) :
    (incomingOriginalSeam x d n hn S anchor w.B (y.val,s)).val.val.2 ≠ 0 := by
  change (incomingProductToSeam x d n (y.val,bandAttachmentTime x d n hn S anchor w.B s)).val.2 ≠ 0
  rw [incomingProductToSeam_normal]
  exact smul_ne_zero (incomingProductRadius_pos x d _).ne' (unknotNormalReadout_complement_ne_zero y)

theorem incomingRegularBandSourcePoint_eq (y : Complement unknotRepresentative) (s : BandOffset w.B.gamma) :
    p012IncomingPhysicalPoint x d S (incomingOriginalSeam x d n hn S anchor w.B (y.val,s)).val
      (incomingRegularBandSeam_normal x d n S hn anchor w y s) =
    incomingSourcePoint x d n S (incomingRegularBandParameter x d n S hn anchor w y s) := by
  apply Subtype.ext
  rw [p012IncomingPhysicalPoint_post]
  rfl

def outgoingRegularBandParameter (y : outgoingRegularBoundaryOpen x d n) (s : BandOffset w.B.gamma) :
    outgoingRegularBoundaryOpen x d n × Completion.PositiveTime :=
  (y,bandPositiveTime x d n S hn anchor w s)

variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

def incomingRegularBandFibre (y : Complement unknotRepresentative) (s : BandOffset w.B.gamma) :
    InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ]
      Fiber S.bundle (incomingSourcePoint x d n S (incomingRegularBandParameter x d n S hn anchor w y s)) := by
  let J := (initialFrame S hS hAb anchor).symm.trans
    (p012IncomingPhysicalFrame x d S hS anchor hR hAb
      (incomingOriginalSeam x d n hn S anchor w.B (y.val,s)).val
      (incomingRegularBandSeam_normal x d n S hn anchor w y s))
  exact (incomingRegularBandSourcePoint_eq x d n S hn anchor w y s) ▸ J

#print axioms incomingRegularBandSourcePoint_eq
#print axioms incomingRegularBandFibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
