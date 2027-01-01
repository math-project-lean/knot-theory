import CT01ActualOutgoingAbsCoordinate
import CT01ActualOriginalSigmaIntegralH2Bound
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOriginalSigmaIntegralPrimitive
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualCapIntrinsicCollar
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01OriginalClockPrismLocalization CT01OriginalRetainedSignedSuppliers CT01OriginalIncomingExactSeamFill
open CT01OriginalRetainedCylinderRestriction CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusEnds
open CT01OriginalGivenAnnulusPositiveAngularEndpoint CT01OriginalSignedCT08PositivePointedClass
open CT01OriginalIntegralClockRectangle CT01OriginalOutgoingPointedProduct CT01ActualRetainedClockAngleSquare
open CT01ActualOutgoingPointExcision CT01ActualOutgoingSquarePair
open CT01ActualOutgoingIntegerCoordinate CT01ActualOutgoingAbsCoordinate CT01OriginalSignedCT08SameCutCycle
open Geometry.GP03.OriginalIntegralDegreeTwo
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "HZ" => integralSingularHomology 2 Y
local notation "M" => PuncturedSource d.disk
local notation "O" => outgoingParameterOpen x d
local notation "B" => unitInterval × Circle

/-- Exactly the old physical midpoint puncture, with its actual checked
local coordinate. This is not an arbitrary linear map on homology. -/
def sameQAbsoluteIntegralCoordinate (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    HZ →ₗ[ℤ] ℤ :=
  let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt} : Set Y)ᶜ
  (originalOutgoingIntegralPointCoordinate x d G t η hη hlt).comp (integralAbsoluteToRelative 2 A)


/-- The literal integral closed chain gets a primitive generator and the
unique +1 class on the exact same physical q. The whole absolute H₂
basis is the same local point coordinate, not a separately selected generator. -/
def SameQPrimitive (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val)
    (Z : (chains Y).X 2) (hZ : (chains Y).d 2 1 Z = 0) : Prop :=
  let L0 := sameQAbsoluteIntegralCoordinate x d G t η hη hlt
  let c := classOfActualClosedTwoChain x d G Z hZ
  ∃ E : HZ ≃ₗ[ℤ] ℤ, E.toLinearMap = L0 ∧ L0 c = 1 ∧
    (∀ z : HZ, L0 z = 1 → z = c) ∧
    (∀ z : HZ, z = (L0 z) • c) ∧
    (∀ (m : ℤ) (z : HZ), m • z = c → IsUnit m)

theorem primitiveOfActualSameQChain
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val)
    (Z : (chains Y).X 2) (hZ : (chains Y).d 2 1 Z = 0)
    (U : (chains Y).X 3)
    (V : (chains (({sameOutgoingPoint x d G t η hη hlt} : Set Y)ᶜ : Set Y)).X 2)
    (h : let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt} : Set Y)ᶜ
         Z - rectangleZ (exactNativeSquarePosting x d G t η hη hlt) =
           (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V) :
    SameQPrimitive x d G t η hη hlt Z hZ := by
  let L0 := sameQAbsoluteIntegralCoordinate x d G t η hη hlt
  let c := classOfActualClosedTwoChain x d G Z hZ
  have h1 : L0 c = 1 :=
    original_closed_two_chain_has_same_q_integral_unit x d G t η hη hlt Z hZ U V h
  let E := originalSigmaH2NormalizedBy x d G L0 c h1
  have hE : E.toLinearMap = L0 := rfl
  have inj : Function.Injective L0 := by
    rw [← hE]
    exact E.injective
  refine ⟨E,hE,h1,?_,?_,?_⟩
  · intro z hz
    exact inj (hz.trans h1.symm)
  · intro z
    apply inj
    have s : L0 ((L0 z) • c) = L0 z • L0 c := map_zsmul L0.toAddMonoidHom (L0 z) c
    rw [s,h1]
    exact (mul_one (L0 z)).symm
  · intro m z hz
    apply isUnit_iff_dvd_one.mpr
    refine ⟨L0 z,?_⟩
    have s : L0 (m • z) = m • L0 z := map_zsmul L0.toAddMonoidHom m z
    exact h1.symm.trans ((congrArg L0 hz).symm.trans s)

/-- The original arbitrary normalized annulus chain, with the **same** two
signed retained prisms and true cap fills from r367, produces a literal
closed cycle and the uniquely positive primitive integral H₂ generator.
The original small cut, angle, sign and physical q are unchanged. -/
theorem original_CT08_same_cut_integral_primitive
    (t ti : T) (ht : t.val < capCollarWidth x d) (η : ℝ) (hη : 0 < η) (hlt : η < t.val)
    (z : (chains M).X 2) (hz : SourceFundamentalCycle d.disk z)
    (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    ∃ a b : (chains Circle).X 1,
      (chains Circle).d 1 0 a = 0 ∧ (chains Circle).d 1 0 b = 0 ∧
      (chains M).d 2 1 z =
        (push (sourceAnnulusSlice d.disk 0)).f 1 a + (push (sourceAnnulusSlice d.disk 1)).f 1 b ∧
      ∃ Pi Po : (chains B).X 2, ∃ i : (chains physicalIncomingDisk).X 2, ∃ o : (chains O).X 2,
        (chains B).d 2 1 Pi = (push (prismEnd 1)).f 1 a - (push (prismEnd 0)).f 1 a ∧
        (chains B).d 2 1 Po = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b ∧
        (chains physicalIncomingDisk).d 2 1 i = -(push (originalIncomingAngleSeam x d ti)).f 1 a ∧
        (chains O).d 2 1 o = (push (outgoingSeam x d G t)).f 1 b ∧
        let r := (push (exactCT08CoreLift x d G)).f 2 z +
          (push (exactCT08IncomingClock x d G ti)).f 2 Pi + (push (outgoingOriginalCylinder x d G t)).f 2 Po
        let Z := (push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 i -
          (push (physicalCapMap x d G)).f 2 o
        ∃ hZ : (chains Y).d 2 1 Z = 0, SameQPrimitive x d G t η hη hlt Z hZ := by
  obtain ⟨a,b,da,db,e,Pi,Po,i,o,hdPi,hdPo,hdi,hdo,hZ,U,V,h⟩ :=
    original_CT08_same_cut_closed_and_positive_pointed x d G t ti ht η hη hlt z hz p hp
  exact ⟨a,b,da,db,e,Pi,Po,i,o,hdPi,hdPo,hdi,hdo,hZ,
    primitiveOfActualSameQChain x d G t η hη hlt _ hZ U V h⟩

#print axioms sameQAbsoluteIntegralCoordinate
#print axioms primitiveOfActualSameQChain
#print axioms original_CT08_same_cut_integral_primitive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOriginalSigmaIntegralPrimitive
