import CT01ActualRetainedClockAngleSquare
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalRetainedCylinderRestriction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031049 GP031050 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
open CT01CurrentLiteralSourceCircleHomeomorph CT01CurrentSurfaceCompactCoverPullback
open CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
open SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01ActualRetainedClockAngleSquare CT01CurrentOutgoingPhysicalProductCollar CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "J" => unitInterval
local notation "Q" => unitInterval × unitInterval
local notation "R" => originalSurfacePortion x d G

/-- This is literally the true/outgoing branch of the original CT08
retained-clock cylinder formula, not a new radial cap homotopy. -/
def outgoingOriginalCylinder (t : T) : C(J × Circle,R) := by
  let B : C(Circle,SourceBoundary d.disk) :=
    ⟨outerSourceBoundary d.disk,(outerSourceCircle_smooth d.disk).continuous.subtype_mk _⟩
  let C : C(J,EndTime) :=
    ⟨fun u => ⟨u.val*(2+t.val),mul_nonneg u.property.1 (capAttachmentShift x d t).property.le⟩,
      (continuous_subtype_val.mul continuous_const).subtype_mk _⟩
  have ce : Continuous (surfaceEnd d.disk) := by
    change Continuous (endMap (SourceBoundary d.disk))
    exact continuous_quot_mk.comp continuous_inr
  let H : C(J × Circle,Completion.Surface d.disk) :=
    ⟨fun p => surfaceEnd d.disk (B p.2,C p.1),
      ce.comp ((B.continuous.comp continuous_snd).prodMk (C.continuous.comp continuous_fst))⟩
  have inside (p : J × Circle) : H p ∈ originalSurfacePortion x d G := by
    change p.1.val*(2+t.val) < (1+capAttachmentWidth x d)+1
    refine (mul_le_of_le_one_left (capAttachmentShift x d t).property.le p.1.property.2).trans_lt ?_
    linarith [t.property.2]
  exact ⟨fun p => ⟨H p,inside p⟩,H.continuous.subtype_mk _⟩

def cylinderFraction (t s : T) (hs : s.val ≤ t.val) : J := by
  have hp : 0 < 2 + t.val := by linarith [t.property.1]
  refine ⟨(2+s.val)/(2+t.val),div_nonneg ?_ hp.le,(div_le_one hp).mpr ?_⟩
  · linarith [s.property.1]
  · linarith

/-- On the actual outgoing collar, the full original retained clock cylinder
is exactly the original CP1254 retained lift after the normalized time readback. -/
theorem outgoingOriginalCylinder_native_readback
    (t s : T) (hs : s.val ≤ t.val) (θ : Circle) :
    outgoingOriginalCylinder x d G t (cylinderFraction x d t s hs,θ) =
      toRetainedOuter x d G ((ct01_current_outgoing_physical_collar_model x d G) (θ,s)) := by
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := G.ambientCharts
  let := G.ambientManifold
  let P := outgoingOriginalCylinder x d G t (cylinderFraction x d t s hs,θ)
  have htime : ((cylinderFraction x d t s hs).val * (2+t.val)) = 2+s.val := by
    change ((2+s.val)/(2+t.val))*(2+t.val) = 2+s.val
    have hp : 2 + t.val ≠ 0 := by linarith [t.property.1]
    exact div_mul_cancel₀ _ hp
  have hP : P.val = actualOpenSurfaceEnd d.disk true (θ,capAttachmentShift x d s) := by
    change surfaceEnd d.disk (outerSourceBoundary d.disk θ,⟨_,_⟩) =
      surfaceEnd d.disk (outerSourceBoundary d.disk θ,positiveTimeToEndTime (capAttachmentShift x d s))
    congr 1
    exact Prod.ext rfl (Subtype.ext htime)
  let a := (outgoing_parameter_seam_glue x d G θ s).choose
  let b := (outgoing_parameter_seam_glue x d G θ s).choose_spec.choose
  have pair := (outgoing_parameter_seam_glue x d G θ s).choose_spec.choose_spec
  have hPb : P = b := by
    apply Subtype.ext
    apply G.surfaceEmbedding.isEmbedding.injective
    change surfaceMap d.disk P.val = (originalSurfacePointInPiece x d G b).val
    rw [hP,actualOpenSurfaceEnd_ambient,pair.2.1]
    rfl
  have hpost : retainedInDivisor x d G b = pushedOutgoingToFull x d G a :=
    Subtype.ext pair.2.2.symm
  apply (retainedInDivisor_open x d G).injective
  change retainedInDivisor x d G P = _
  rw [hPb,hpost,toRetainedOuter_eq]
  rfl

private theorem outgoingClock_le (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) (u : J) :
    (outgoingClock x d t η hη hlt u).val ≤ t.val := by
  change t.val-η+η*u.val ≤ t.val
  nlinarith [u.property.2]

/-- Same literal local square in the original global cylinder, with clock
first and increasing outer angle second. This is an equality in the
original retained carrier before physical posting or taking homology. -/
theorem outgoingRetainedSquare_is_originalCylinder_restriction
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) (w : Q) :
    let s := outgoingClock x d t η hη hlt w.1
    outgoingOriginalCylinder x d G t
      (cylinderFraction x d t s (outgoingClock_le x d t η hη hlt w.1),
        Circle.exp (outgoingAngle w.2)) =
      outgoingRetainedSquare x d G t η hη hlt w :=
  outgoingOriginalCylinder_native_readback x d G t _ _ _

#print axioms outgoingOriginalCylinder_native_readback
#print axioms outgoingRetainedSquare_is_originalCylinder_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalRetainedCylinderRestriction
