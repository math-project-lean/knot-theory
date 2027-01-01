import CT01OriginalCT08FourField
import CT01OriginalCT08LiteralRationalUniqueness
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold unitInterval BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08RationalFourField
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceAnnulusPrism NativeActualOriginalSourceEuler
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualCapIntrinsicCollar
open GP031044Record GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01OriginalClockPrismLocalization CT01OriginalRetainedSignedSuppliers CT01OriginalIncomingExactSeamFill
open CT01OriginalRetainedCylinderRestriction CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusEnds
open CT01OriginalGivenAnnulusPositiveAngularEndpoint CT01OriginalSignedCT08PositivePointedClass
open CT01OriginalIntegralClockRectangle CT01OriginalOutgoingPointedProduct CT01ActualRetainedClockAngleSquare
open CT01OriginalSignedCT08CycleConstruction CT01OriginalSignedCT08SameCutCycle
open CT01ActualOriginalSurfaceRay CT01ActualGlobalSmoothOrientation CT01ActualAffineChartPositive
open CT01ActualOutgoingAbsCoordinate CT01ActualOutgoingPointExcision CT01ActualOutgoingSquarePair
open CT01ActualSelectedPointGivenChart CT01ActualSmoothOrientationSection CT01OriginalSourceAnnulusEuler
open Geometry.GP03.OriginalEulerRanks
open CT01OriginalCT08FourField CT01OriginalCT08LiteralRationalUniqueness
open CT01LiteralIntegralRationalAbsolute CT01LiteralRationalOriginalPointMark
open CT01ActualSmoothChartSign CT01OriginalOutgoingPositiveIntegralFill
open NativeActualOriginalSourceFundamentalCycle
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "M" => PuncturedSource d.disk
local notation "Out" => outgoingParameterOpen x d
local notation "B" => unitInterval × Circle
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem original_CT08_rational_four_field_export (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    (Nonempty (M ≃ₜ Circle × unitInterval) ∧ TopologyData.surfaceEuler (d:=d.disk) = 0) ∧
    (∃ orient : SmoothOrientation (n:=2) Y,
       (∀ y w, 0 < orient.topForm y w ↔ actualSigmaRay x d G P y w) ∧
       ∃ selected : AbsoluteH Y 2,
       (∀ (p : Y) (C : E ≃L[ℝ] E),
          0 < C.toContinuousLinearMap.det * physicalSurfaceChartCoefficient orient p p →
          (absoluteRestriction 2 {p}).hom selected = rationalOriginalPhysicalPointMark p C) ∧
       ∀ (t ti : T) (_ht : t.val < capCollarWidth x d) (η : ℝ) (_hη : 0 < η) (_hlt : η<t.val)
         (z : (chains M).X 2) (_hz : SourceFundamentalCycle d.disk z),
       ∃ a b : (chains Circle).X 1,
         (chains Circle).d 1 0 a = 0 ∧ (chains Circle).d 1 0 b = 0 ∧
         (chains M).d 2 1 z =
           (push (sourceAnnulusSlice d.disk 0)).f 1 a + (push (sourceAnnulusSlice d.disk 1)).f 1 b ∧
         ∃ Pi Po : (chains B).X 2, ∃ i : (chains physicalIncomingDisk).X 2, ∃ o : (chains Out).X 2,
           (chains B).d 2 1 Pi = (push (prismEnd 1)).f 1 a - (push (prismEnd 0)).f 1 a ∧
           (chains B).d 2 1 Po = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b ∧
           (chains physicalIncomingDisk).d 2 1 i = -(push (originalIncomingAngleSeam x d ti)).f 1 a ∧
           (chains Out).d 2 1 o = (push (outgoingSeam x d G t)).f 1 b ∧
           let r := (push (exactCT08CoreLift x d G)).f 2 z +
             (push (exactCT08IncomingClock x d G ti)).f 2 Pi + (push (outgoingOriginalCylinder x d G t)).f 2 Po
           let Z := (push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 i -
             (push (physicalCapMap x d G)).f 2 o
           (∃ L : Set R, IsCompact L ∧ SupportedIn 2 L r) ∧
           ∃ hZ : (chains Y).d 2 1 Z = 0,
             (integerToRationalAbsoluteH Y 2).hom (classOfActualClosedTwoChain x d G Z hZ) =
               selected) ∧
    (∀ N ≥ 3, originalFilledEulerCutoff x d G N =
       TopologyData.surfaceEuler (d:=d.disk) + 1 + originalRetainedBandEuler) := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  obtain ⟨annulus,⟨orient,ray,caps⟩,euler⟩ := original_CT08_integral_four_field_export x d G P
  obtain ⟨t₀,ht₀,_⟩ := existsOriginalOutgoingTrimPositiveIntegralFill x d G
  let η₀ := t₀.val / 2
  have htp : 0 < t₀.val := t₀.property.1
  have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
  have hh₀ : η₀ < t₀.val := by dsimp [η₀]; linarith
  obtain ⟨a₀,b₀,_,_,_,Pi₀,Po₀,i₀,o₀,_,_,_,_,_,hZ₀,mark₀⟩ :=
    caps t₀ t₀ ht₀ η₀ hη₀ hh₀ (originalSourceAnnulusTwoChain d.disk)
      (actualOriginalSourceAnnulusFundamentalCycle d.disk)
  let r₀ := (push (exactCT08CoreLift x d G)).f 2 (originalSourceAnnulusTwoChain d.disk) +
    (push (exactCT08IncomingClock x d G t₀)).f 2 Pi₀ + (push (outgoingOriginalCylinder x d G t₀)).f 2 Po₀
  let Z₀ := (push (retainedMap x d G)).f 2 r₀ + (push (incomingMap x d G)).f 2 i₀ -
    (push (physicalCapMap x d G)).f 2 o₀
  let c₀ := classOfActualClosedTwoChain x d G Z₀ hZ₀
  let chosen : AbsoluteH Y 2 := (integerToRationalAbsoluteH Y 2).hom c₀
  have point₀ := rationalActualPositiveAbsolute_restriction orient c₀ mark₀
  refine ⟨annulus,⟨orient,ray,chosen,point₀,?_⟩,euler⟩
  intro t ti ht η hη hlt z hz
  obtain ⟨a,b,ha,hb,hs,Pi,Po,i,o,hPi,hPo,hi,ho,hSupp,hZ,mark⟩ := caps t ti ht η hη hlt z hz
  let r := (push (exactCT08CoreLift x d G)).f 2 z +
    (push (exactCT08IncomingClock x d G ti)).f 2 Pi + (push (outgoingOriginalCylinder x d G t)).f 2 Po
  let Z := (push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 i -
    (push (physicalCapMap x d G)).f 2 o
  let c := classOfActualClosedTwoChain x d G Z hZ
  let q := sameOutgoingPoint x d G t₀ η₀ hη₀ hh₀
  let corr := surfacePointCorrection orient q
  have hc := surfacePointCorrection_pos orient q
  have point := rationalActualPositiveAbsolute_restriction orient c mark
  refine ⟨a,b,ha,hb,hs,Pi,Po,i,o,hPi,hPo,hi,ho,hSupp,hZ,?_⟩
  exact original_CT08_rational_absolute_restriction_at_legal_q_injective x d G t₀ ht₀ η₀ hη₀ hh₀
    ((point q corr hc).trans (point₀ q corr hc).symm)

#print axioms original_CT08_rational_four_field_export
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08RationalFourField
