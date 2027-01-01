import CT01OriginalRetainedCylinderRestriction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalOutgoingPointedProduct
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
open CategoryTheory
open CT01ActualRetainedClockAngleSquare CT01OriginalRetainedCylinderRestriction
open CT01OutgoingCutSignedClosure
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "J" => unitInterval
local notation "Y" => OriginalSigma x d G
local notation "Q" => unitInterval × unitInterval
local notation "B" => unitInterval × Circle

def bandMidClock : J := ⟨(1/2 : ℝ),by constructor <;> norm_num⟩

def bandAnglePoint : Circle := Circle.exp Real.pi

def outwardBand (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) : C(B,Y) :=
  ⟨fun p => ct01CurrentOutgoingPhysicalProduct x d G (p.2,outgoingClock x d t η hη hlt p.1),by
    have hcl : Continuous (outgoingClock x d t η hη hlt) :=
      (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
    exact (ct01_current_outgoing_physical_product_open x d G).continuous.comp
      (continuous_snd.prodMk (hcl.comp continuous_fst))⟩

theorem outwardBand_injective (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) :
    Injective (outwardBand x d G t η hη hlt) := by
  intro u v h
  have he := (ct01_current_outgoing_physical_product_open x d G).injective h
  apply Prod.ext
  · apply Subtype.ext
    have htime := congrArg (fun p : Circle × T => p.2.val) he
    change t.val-η+η*u.1.val = t.val-η+η*v.1.val at htime
    nlinarith
  · exact congrArg Prod.fst he

theorem outwardBand_clockCylinder (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) (p : B) :
    let s := outgoingClock x d t η hη hlt p.1
    ∃ h : s.val ≤ t.val,
      retainedMap x d G (outgoingOriginalCylinder x d G t
        (cylinderFraction x d t s h,p.2)) = outwardBand x d G t η hη hlt p := by
  let s := outgoingClock x d t η hη hlt p.1
  have hs : s.val ≤ t.val := by
    change t.val-η+η*p.1.val ≤ t.val
    nlinarith [p.1.property.2]
  refine ⟨hs,?_⟩
  rw [outgoingOriginalCylinder_native_readback]
  exact toRetainedOuter_eq x d G _

/-- Exact preimage of the outgoing physical midpoint on the actual whole
angular band, not merely on the already selected square arc. -/
theorem outwardBand_midpoint_preimage (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) :
    let f := outwardBand x d G t η hη hlt
    let m : B := (bandMidClock,bandAnglePoint)
    f ⁻¹' ({f m} : Set Y) = ({m} : Set B) := by
  dsimp only
  ext p
  constructor
  · intro h
    apply Set.mem_singleton_iff.mpr
    exact outwardBand_injective x d G t η hη hlt (Set.mem_singleton_iff.mp h)
  · rintro ⟨⟩
    rfl

def outwardBandPairMap (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) :
    let f := outwardBand x d G t η hη hlt
    let m : B := (bandMidClock,bandAnglePoint)
    (TopPair.ofSubset (X:=TopCat.of B) ({m} : Set B)ᶜ) ⟶
      (TopPair.ofSubset (X:=TopCat.of Y) ({f m} : Set Y)ᶜ) := by
  dsimp only
  apply TopPair.ofSubsetMap (TopCat.ofHom (outwardBand x d G t η hη hlt))
  intro w hw hw'
  exact hw (outwardBand_injective x d G t η hη hlt hw')

def outwardAngularArc : C(Q,B) :=
  ⟨fun p => (p.1,Circle.exp (outgoingAngle p.2)),
    continuous_fst.prodMk (Circle.exp.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_subtype_val)).comp continuous_snd))⟩

theorem outwardAngularArc_post (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) :
    (outwardBand x d G t η hη hlt).comp outwardAngularArc =
      (retainedMap x d G).comp (outgoingRetainedSquare x d G t η hη hlt) := by
  apply ContinuousMap.ext
  intro w
  exact (outgoingRetainedSquare_post x d G t η hη hlt w).symm

theorem outwardAngularArc_midpoint :
    outwardAngularArc (bandMidClock,bandMidClock) = (bandMidClock,bandAnglePoint) := by
  apply Prod.ext
  · rfl
  · change Circle.exp (Real.pi/2+Real.pi*(1/2)) = Circle.exp Real.pi
    congr 1
    ring

/-- Exact puncture complement in the angle–clock product, in the form
needed by relative product excision for an angular chain comparison. -/
theorem outwardBand_puncture_complement :
    ({(bandMidClock,bandAnglePoint)} : Set B)ᶜ =
      (({bandMidClock} : Set J)ᶜ ×ˢ (univ : Set Circle)) ∪
        ((univ : Set J) ×ˢ ({bandAnglePoint} : Set Circle)ᶜ) := by
  ext p
  by_cases h1 : p.1 = bandMidClock <;> by_cases h2 : p.2 = bandAnglePoint <;>
    simp [Prod.ext_iff,h1,h2]

#print axioms outwardBand_injective
#print axioms outwardBand_clockCylinder
#print axioms outwardBand_midpoint_preimage
#print axioms outwardBandPairMap
#print axioms outwardAngularArc_post
#print axioms outwardAngularArc_midpoint
#print axioms outwardBand_puncture_complement
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalOutgoingPointedProduct
