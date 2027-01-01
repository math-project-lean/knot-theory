import CT01OriginalOutgoingPointedProduct
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalFullClockRestriction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open CT01OutgoingCutSignedClosure CT01OriginalRetainedCylinderRestriction
open CT01ActualRetainedClockAngleSquare CT01OriginalOutgoingPointedProduct
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "B" => unitInterval × Circle

#print Completion.Surface
#print Completion.Attach
#print Completion.seamSetoid
#print Completion.surfaceEnd
#print Completion.endMap

def fullClockCut (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) : unitInterval :=
  cylinderFraction x d t (outgoingClock x d t η hη hlt 0) (by
    change t.val-η+η*0 ≤ t.val
    linarith)

def embedThinClock (a : unitInterval) : C(B,B) :=
  ⟨fun z => (⟨a.val+(1-a.val)*z.1.val,
    add_nonneg a.property.1 (mul_nonneg (sub_nonneg.mpr a.property.2) z.1.property.1),
    by
      have h := mul_le_mul_of_nonneg_left z.1.property.2 (sub_nonneg.mpr a.property.2)
      linarith⟩,z.2),
    ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk continuous_snd⟩

def fullClockPost (t : T) : C(B,Y) :=
  (retainedMap x d G).comp (outgoingOriginalCylinder x d G t)

theorem fullClockPost_restricts_exact_thin (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) :
    (fullClockPost x d G t).comp (embedThinClock (fullClockCut x d t η hη hlt)) =
      outwardBand x d G t η hη hlt := by
  apply ContinuousMap.ext
  intro p
  obtain ⟨h,hp⟩ := outwardBand_clockCylinder x d G t η hη hlt p
  change retainedMap x d G (outgoingOriginalCylinder x d G t
    (cylinderFraction x d t (outgoingClock x d t η hη hlt p.1) h,p.2)) = _ at hp
  have eq : embedThinClock (fullClockCut x d t η hη hlt) p =
      (cylinderFraction x d t (outgoingClock x d t η hη hlt p.1) h,p.2) := by
    apply Prod.ext
    · apply Subtype.ext
      change ((2+(t.val-η+η*0))/(2+t.val)) +
        (1-(2+(t.val-η+η*0))/(2+t.val))*p.1.val =
        (2+(t.val-η+η*p.1.val))/(2+t.val)
      have ht : (2+t.val) ≠ 0 := by linarith [t.property.1]
      field_simp [ht]
      ring
    · rfl
  change retainedMap x d G (outgoingOriginalCylinder x d G t
    (embedThinClock (fullClockCut x d t η hη hlt) p)) = _
  rw [eq]
  exact hp

#print axioms fullClockPost_restricts_exact_thin
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalFullClockRestriction
