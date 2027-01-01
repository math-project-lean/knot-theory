import CT01ActualAffinePair
import CT01ActualOutgoingNativeParity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped ContDiff Manifold unitInterval Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffineClockLift
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceCollarFrame
open CT01ActualSquarePlaneAffine CT01ActualRetainedClockAngleSquare CT01OriginalOutgoingPointedProduct
open GP031056 CT01ActualOutgoingNativeParity
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => SurfaceAngleTimeModel
local notation "I2" => 𝓡 2
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)
local notation "Q" => unitInterval × unitInterval

/-- In raw storage (angle,time), the derivative of the actual centered
normalized (clock,angle) square chart. -/
def normalizedOutgoingRawLinear (η : ℝ) : E →L[ℝ] (ℝ × ℝ) :=
  ((Real.pi/2) • (EuclideanSpace.proj (1:Fin 2))).prod
    ((η/2) • (EuclideanSpace.proj (0:Fin 2)))

def normalizedOutgoingRaw (t η : ℝ) (z : E) : ℝ × ℝ :=
  (Real.pi,t-η/2) + normalizedOutgoingRawLinear η z

theorem normalizedOutgoingRaw_derivative (t η : ℝ) (z : E) :
    HasFDerivAt (normalizedOutgoingRaw t η) (normalizedOutgoingRawLinear η) z :=
  (normalizedOutgoingRawLinear η).hasFDerivAt.const_add _

theorem normalizedOutgoingRaw_basis (η : ℝ) (i : Fin 2) :
    normalizedOutgoingRawLinear η (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      (if i=0 then η/2 else Real.pi/2) • originalSurfaceTimeAngularFrame i := by
  fin_cases i <;> simp [normalizedOutgoingRawLinear,originalSurfaceTimeAngularFrame,
    EuclideanSpace.proj,PiLp.proj_apply,Prod.smul_mk]

theorem normalizedOutgoingRaw_basis_positive (η : ℝ) (hη : 0 < η) (i : Fin 2) :
    0 < (if i=0 then η/2 else Real.pi/2) := by
  split <;> positivity

theorem normalizedOutgoingRaw_clockAngle_rectangle (t η : ℝ) (w : Q) :
    normalizedOutgoingRaw t η (planeSquareAffine w) =
      (outgoingAngle w.2,t-η+η*w.1.val) := by
  apply Prod.ext
  · simp [normalizedOutgoingRaw,normalizedOutgoingRawLinear,planeSquareAffine,outgoingAngle,
      EuclideanSpace.proj,PiLp.proj_apply]
    ring
  · simp [normalizedOutgoingRaw,normalizedOutgoingRawLinear,planeSquareAffine,
      EuclideanSpace.proj,PiLp.proj_apply]
    ring

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "T" => capAttachmentTimeOpen x d

/-- Only the open germ is used; outside the native collar this is extended by
the original same-cut midpoint clock. -/
def exactLiftedPlaneAngleClock (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) (z : E) : ℝ × T :=
  clockBack x d (outgoingClock x d t η hη hlt bandMidClock) (normalizedOutgoingRaw t.val η z)

theorem raw_clock_at_zero_mem (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) :
    (normalizedOutgoingRaw t.val η (0:E)).2 ∈ T := by
  have h : (normalizedOutgoingRaw t.val η (0:E)).2 = (outgoingClock x d t η hη hlt bandMidClock).val := by
    simp [normalizedOutgoingRaw,outgoingClock,bandMidClock]
    ring
  rw [h]
  exact (outgoingClock x d t η hη hlt bandMidClock).property

private theorem eventually_exact_lift_ambient (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) :
    pairClock x d ∘ exactLiftedPlaneAngleClock x d t η hη hlt =ᶠ[𝓝 (0:E)]
        normalizedOutgoingRaw t.val η := by
  have hs : IsOpen (T : Set ℝ) := isOpen_Ioo
  have hc := ((normalizedOutgoingRaw_derivative t.val η (0:E)).continuousAt.snd)
  filter_upwards [hc.preimage_mem_nhds (hs.mem_nhds (raw_clock_at_zero_mem x d t η hη hlt))] with z hz
  change (normalizedOutgoingRaw t.val η z).2 ∈ T at hz
  simp [exactLiftedPlaneAngleClock,clockBack,pairClock,hz]

theorem exactLiftedPlaneAngleClock_smooth (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) :
    ContMDiffAt I2 J ∞ (exactLiftedPlaneAngleClock x d t η hη hlt) (0:E) := by
  have hraw : ContDiff ℝ ∞ (normalizedOutgoingRaw t.val η) := by
    exact contDiff_const.add (normalizedOutgoingRawLinear η).contDiff
  exact (clockBack_smoothAt x d (outgoingClock x d t η hη hlt bandMidClock) _
    (raw_clock_at_zero_mem x d t η hη hlt)).comp 0 (hraw.contMDiff 0)

theorem exactLiftedPlaneAngleClock_mfderiv (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) :
    mfderiv I2 J (exactLiftedPlaneAngleClock x d t η hη hlt) (0:E) =
      normalizedOutgoingRawLinear η := by
  let F := exactLiftedPlaneAngleClock x d t η hη hlt
  let S := pairClock x d
  have hs := (pairClock_model x d (F 0)).1
  have hd := (pairClock_model x d (F 0)).2
  have h := mfderiv_comp (0:E) ((hs (F 0)).mdifferentiableAt (by simp))
    ((exactLiftedPlaneAngleClock_smooth x d t η hη hlt).mdifferentiableAt (by simp))
  have ep := eventually_exact_lift_ambient x d t η hη hlt
  have he : mfderiv I2 RP (S ∘ F) (0:E) = normalizedOutgoingRawLinear η :=
    mfderiv_eq_fderiv.trans (ep.fderiv_eq.trans (normalizedOutgoingRaw_derivative t.val η (0:E)).fderiv)
  ext v
  have a := congrArg (fun k : E →L[ℝ] (ℝ×ℝ) => k v) h
  have b := congrArg (fun k : E →L[ℝ] (ℝ×ℝ) => k v) he
  exact (hd _).symm.trans (a.symm.trans b)

open CT01ActualSquarePlaneAffine

theorem exactLiftedPlaneAngleClock_on_rectangle (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val)
    (w : unitInterval × unitInterval) :
    exactLiftedPlaneAngleClock x d t η hη hlt (planeSquareAffine w) =
      (outgoingAngle w.2,outgoingClock x d t η hη hlt w.1) := by
  have r := normalizedOutgoingRaw_clockAngle_rectangle t.val η w
  change clockBack x d _ (normalizedOutgoingRaw t.val η (planeSquareAffine w)) = _
  rw [r]
  exact clockBack_clock x d _ (outgoingAngle w.2,outgoingClock x d t η hη hlt w.1)

theorem exactLiftedPlaneAngleClock_at_center (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) :
    exactLiftedPlaneAngleClock x d t η hη hlt (0:E) =
      (Real.pi,outgoingClock x d t η hη hlt bandMidClock) := by
  have h := exactLiftedPlaneAngleClock_on_rectangle x d t η hη hlt CT01NativeSquareRadial.center
  rw [(CT01ActualAffinePair.planeSquareAffine_zero_iff CT01NativeSquareRadial.center).2 rfl] at h
  have ha : outgoingAngle CT01NativeSquareRadial.center.2 = Real.pi := by
    simp [outgoingAngle,CT01NativeSquareRadial.center,CT01NativeSquareRadial.mid]
    ring
  rw [ha] at h
  exact h

#print axioms exactLiftedPlaneAngleClock_on_rectangle
#print axioms exactLiftedPlaneAngleClock_at_center
#print axioms normalizedOutgoingRaw_derivative
#print axioms normalizedOutgoingRaw_basis
#print axioms normalizedOutgoingRaw_clockAngle_rectangle
#print axioms exactLiftedPlaneAngleClock_smooth
#print axioms exactLiftedPlaneAngleClock_mfderiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffineClockLift
