import KnotHolonomy.ProofContracts20261013.RepresentationShared
import KnotHolonomy.Handoff20261011.TargetPeripheralTransport
import KnotHolonomy.Family.DoubleTwistPreferredLongitudeCalibration
import KnotHolonomy.Family.PresentationAbelianization

/-!
Actual target preferred-boundary carrier and explicit open task 02.04 Goals.
The carrier is computed from the existing positive presentation, normalized
integer character and the original corrected embedded boundary curve. The
transport/eigenphase Goals below are definitions of obligations, not proofs.
No arbitrary loop, arbitrary Prop, identity certificate, or preferred-word
identification is supplied as an input.
-/
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology

namespace KnotHolonomy.ProofContracts20261013.Representation.Preferred
open KnotHolonomy
open KnotHolonomy.Family KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.KnotFramingCorrection
open KnotHolonomy.Family.KnotLongitudeKernel
open KnotHolonomy.Family.PresentationAbelianization
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Dots.Interface KnotHolonomy.Dots.V2
open KnotHolonomy.Topology.CircleFundamentalGroup
open TargetConvention

/-- Normalized abelianization of this actual target group, computed from its fixed positive presentation. -/
def targetAbelianization (m : ℕ) (hm : 2 ≤ m) :
    Abelianization (ComplementGroup (targetRepresentative m)) ≃* Multiplicative ℤ :=
  transportedAbelianization (targetRepresentative m) m (targetPresentation m hm)

/-- Reuse of the existing positive-meridian normalization, not an input certificate. -/
theorem targetAbelianization_meridian (m : ℕ) (hm : 2 ≤ m) :
    targetAbelianization m hm (Abelianization.of (complementMeridian (targetRepresentative m))) =
      Multiplicative.ofAdd (1 : ℤ) :=
  transportedAbelianization_meridian (targetRepresentative m) m (targetPresentation m hm)
    (ActualTargetPresentation.canonicalTargetPresentation_meridian m hm)

def targetIntegerCharacter (m : ℕ) (hm : 2 ≤ m) :
    ComplementGroup (targetRepresentative m) →* Multiplicative ℤ :=
  integerMapOfAbelianization (targetRepresentative m) (targetAbelianization m hm)

/-- The framing integer is calculated from the actual existing framed longitude. -/
def targetFramingInteger (m : ℕ) (hm : 2 ≤ m) : ℤ :=
  framingNumber (targetRepresentative m) (targetIntegerCharacter m hm)

def targetPreferredBoundaryClass (m : ℕ) (hm : 2 ≤ m) : TorusGroup :=
  correctedTorusClass (targetFramingInteger m hm)

def targetPreferredLongitude (m : ℕ) (hm : 2 ≤ m) :
    ComplementGroup (targetRepresentative m) :=
  correctedComplementLongitude (targetRepresentative m) (targetFramingInteger m hm)

/-- An actual embedded Circle map in the same complement, not a formal group word. -/
def targetPreferredComplementMap (m : ℕ) (hm : 2 ≤ m) :
    C(Circle, Complement (targetRepresentative m)) :=
  correctedComplementMap (targetRepresentative m) (targetFramingInteger m hm)

/-- The generic existing geometric theorem instantiated at the actual target data. -/
theorem targetPreferredLongitude_abelianization_zero (m : ℕ) (hm : 2 ≤ m) :
    Abelianization.of (targetPreferredLongitude m hm) = 1 :=
  corrected_longitude_abelianization_zero (targetRepresentative m)
    (targetAbelianization m hm) (targetAbelianization_meridian m hm)

/-- Canonical uniqueness is inside the actual boundary torus with positive core degree. -/
theorem targetPreferredBoundaryClass_unique (m : ℕ) (hm : 2 ≤ m) (q : TorusGroup)
    (hcore : (torusDeckEquiv q).toAdd.2 = 1)
    (hzero : Abelianization.of (boundaryComplementHom (targetRepresentative m) q) = 1) :
    q = targetPreferredBoundaryClass m hm :=
  canonical_oriented_zero_slope_unique (targetRepresentative m)
    (targetAbelianization m hm) (targetAbelianization_meridian m hm) q hcore hzero

/-- The exact geometric construction obligation for the already fixed canonical F. -/
def PreferredBoundaryTransportGoal (m : ℕ) (hm : 2 ≤ m) : Prop :=
  ∃ q : TorusGroup, (torusDeckEquiv q).toAdd.2 = 1 ∧
    boundaryComplementHom (targetRepresentative m) q =
      TargetActualMeridian.canonicalActualTargetGroupEquiv m hm
        (DoubleTwistCanonicalPeripheral.preferredLongitude m)

/-- A resulting identity to establish for the two fixed geometric preferred classes. -/
def PreferredLongitudeTransportGoal (m : ℕ) (hm : 2 ≤ m) : Prop :=
  TargetActualMeridian.canonicalActualTargetGroupEquiv m hm
    (DoubleTwistCanonicalPeripheral.preferredLongitude m) = targetPreferredLongitude m hm

/-- The target positive presentation keeps J on the old source preferred word. -/
def PreferredPresentationGoal (m : ℕ) (hm : 2 ≤ m) : Prop :=
  targetPresentation m hm (targetPreferredLongitude m hm) =
    presentedMeridianFlip m (CPresentation.longitude m)

/-- A separate explicit presented-word calculation, not silently erased in a pullback. -/
def MeridianFlipLongitudeGoal (m : ℕ) : Prop :=
  presentedMeridianFlip m (CPresentation.longitude m) = (CPresentation.longitude m)⁻¹

/-- Relate the computed preferred curve to the actual fixed-radius, fixed-whisker radial loops. -/
def PreferredRadialWordGoal (m : ℕ) (hm : 2 ≤ m) : Prop :=
  targetPreferredLongitude m hm =
    (targetBasedMeridian m) ^ (-targetFramingInteger m hm) * targetBasedRadialLongitude m

/-- Exact same-vector phase receiver on the matching positive physical branch.
Its inverse longitude phase is an explicit open sign/calibration obligation;
it is not asserted from meridian equality or from the radial Circle lift. -/
def FrozenPreferredEigenphaseGoal (m : ℕ) (hm : 2 ≤ m)
    (x : ParameterInterval m) (hx : x ∈ spectralParameters m)
    (t : fullBirthParameterOpen m hm) : Prop :=
  0 < t.val → KnotHolonomy.Dots.Development.FlatCorrespondence.birthPhaseAngle m t.val = RepresentationInput.angle m x →
    RepresentationInput.eigenvector m hm x hx ≠ 0 ∧
      (targetFullRepresentation m hm t (targetBasedMeridian m) : SU2Characters.CMatrix).mulVec
          (RepresentationInput.eigenvector m hm x hx) =
        RepresentationInput.meridianPhase m hm x • RepresentationInput.eigenvector m hm x hx ∧
      (targetFullRepresentation m hm t (targetPreferredLongitude m hm) : SU2Characters.CMatrix).mulVec
          (RepresentationInput.eigenvector m hm x hx) =
        (DoubleTwistPreferredLongitudeCalibration.explicitLongitudePhase m hm x)⁻¹ •
          RepresentationInput.eigenvector m hm x hx

/-- Task 02.04's precise remaining output, on fixed actual carriers and choices. -/
def Goal (m : ℕ) (hm : 2 ≤ m) : Prop :=
  PreferredBoundaryTransportGoal m hm ∧
  PreferredLongitudeTransportGoal m hm ∧
  PreferredPresentationGoal m hm ∧
  MeridianFlipLongitudeGoal m ∧
  PreferredRadialWordGoal m hm ∧
  ∀ (x : ParameterInterval m) (hx : x ∈ spectralParameters m)
    (t : fullBirthParameterOpen m hm), FrozenPreferredEigenphaseGoal m hm x hx t

end KnotHolonomy.ProofContracts20261013.Representation.Preferred
