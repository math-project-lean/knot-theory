import CT01ActualAffineClockLift
import CT01ActualAffineChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold unitInterval BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffinePostingGerm
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031044Record GP031045V2 GP031050
open KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceCollarFrame
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open CT01ActualAffineClockLift CT01ActualAffineChart CT01ActualSquarePlaneAffine
open CT01ActualOutgoingSquarePair CT01ActualOutgoingPointExcision CT01ActualOutgoingPointIso
open CT01ActualOutgoingPostedFrame CT01ActualRetainedClockAngleSquare
open CT01OriginalOutgoingPointedProduct
open CT01CurrentOutgoingPhysicalProductCollar
attribute [local instance] quotientTopology
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => SurfaceAngleTimeModel
local notation "I2" => 𝓡 2
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G

def exactPlaneOutgoingPosting (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) : E → Y :=
  actualPostedOutgoingAngle x d G ∘ exactLiftedPlaneAngleClock x d t η hη hlt

theorem exactPlaneOutgoingPosting_zero (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) :
    exactPlaneOutgoingPosting x d G t η hη hlt (0:E) = sameOutgoingPoint x d G t η hη hlt := by
  unfold exactPlaneOutgoingPosting
  change actualPostedOutgoingAngle x d G (exactLiftedPlaneAngleClock x d t η hη hlt 0) = _
  rw [exactLiftedPlaneAngleClock_at_center]
  rfl

theorem exactPlaneOutgoingPosting_rectangle (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val)
    (w : unitInterval × unitInterval) :
    exactPlaneOutgoingPosting x d G t η hη hlt (planeSquareAffine w) =
      exactNativeSquarePosting x d G t η hη hlt w := by
  unfold exactPlaneOutgoingPosting
  change actualPostedOutgoingAngle x d G (exactLiftedPlaneAngleClock x d t η hη hlt (planeSquareAffine w)) = _
  rw [exactLiftedPlaneAngleClock_on_rectangle]
  exact (outgoingRetainedSquare_post x d G t η hη hlt w).symm

theorem exactPlaneOutgoingPosting_germ (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) :
    (↑(originalOutgoingPointAffineChart x d G t η hη hlt).symm : E → Y) =ᶠ[𝓝 (0:E)]
      exactPlaneOutgoingPosting x d G t η hη hlt := by
  let e := originalOutgoingPointAffineChart x d G t η hη hlt
  let C := sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt
  obtain ⟨ey,hy⟩ := originalOutgoingPointAffineChart_at_q x d G t η hη hlt
  have ht : (0:E) ∈ e.target := hy ▸ e.map_source ey
  filter_upwards [e.open_target.mem_nhds ht] with z hz
  let v := e.symm z
  let w := C.symm v
  have hvs : v ∈ e.source := e.map_target hz
  have hc : v ∈ C.target := hvs.1
  have zw : planeSquareAffine w = z := e.right_inv hz
  change v = exactPlaneOutgoingPosting x d G t η hη hlt z
  calc
    v = exactNativeSquarePosting x d G t η hη hlt w :=
      (C.right_inv hc).symm.trans (actual_square_chart_same_posting x d G t η hη hlt w)
    _ = exactPlaneOutgoingPosting x d G t η hη hlt (planeSquareAffine w) :=
      (exactPlaneOutgoingPosting_rectangle x d G t η hη hlt w).symm
    _ = _ := congrArg (exactPlaneOutgoingPosting x d G t η hη hlt) zw

#print axioms exactPlaneOutgoingPosting_zero
#print axioms exactPlaneOutgoingPosting_rectangle
#print axioms exactPlaneOutgoingPosting_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffinePostingGerm
