import CT04ActualTopRelativeTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualNamedIntegralHTop
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d




open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
local notation "E" => ct01CurrentRetainedOpenChart x d G
local notation "M" => capAttachmentOriginalPiece x d G

open CT04ActualAmbientChainClosure

open CT05Packet CT06OriginalCapNaturality CT06NativeCapHomology
open CT06OriginalFrontCap24 CT06OriginalAbsoluteForgetSquare CT06LiteralGlobalPaddingHomotopy
open CT05OriginalWPositiveSeam CT05OriginalInwardPadding CT01CurrentFixedClockSeamHomeomorph

open CT05CompactCutPair

open CT04ActualTopRelativeTransport

private def exactTopRep (pair : TopPair.{0})
    (z : (pair.singularChainComplex (coef ℤ)).X 4)
    (hz : (pair.singularChainComplex (coef ℤ)).d 4 3 z = 0) : TopRep ℤ pair :=
  ⟨z,by
    change (pair.singularChainComplex (coef ℤ)).d 4 ((ComplexShape.down ℕ).next 4) z = 0
    rw [ChainComplex.next_nat_succ 3]
    exact hz⟩

/-- The integral hTop input for the literal CT06 receiver. Both named
relative classes come from the same corrected original ambient cycle,
not a reselected abstract generator of a cyclic group. -/
theorem actual_CT04_same_primal_named_integral_hTop
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    let := actualAmbientTopology x d G
    let WP := originalWPair x d
    let XP := originalXCapsPair x d G
    let πW := WP.singularChainComplexπ (coef ℤ)
    let πX := XP.singularChainComplexπ (coef ℤ)
    ∃ (e : (chains J).X 3) (c : C(J,↥V)) (B : (chains ↥V).X 4)
      (P Z : (chains X).X 4) (w : TopRep ℤ WP) (u : TopRep ℤ XP),
      (push (singularSubspaceInclusion (J : Set W))).f 3 e = (chains W).d 4 3 D.ambientCycle ∧
      (singularSubspaceInclusion V).comp c = actualCT09PositiveBoundaryInX x d G K.clock ∧
      (chains ↥V).d 4 3 B = (push c).f 3 e ∧
      (chains X).d 4 3 P =
        (push (actualCT09PositiveBoundaryInX x d G K.clock)).f 3 e -
          (push ((actualCT09WInX x d G).comp (singularSubspaceInclusion (J : Set W)))).f 3 e ∧
      Z = (push (actualCT09WInX x d G)).f 4 D.ambientCycle + P -
        (push (singularSubspaceInclusion V)).f 4 B ∧
      (chains X).d 4 3 Z = 0 ∧
      w.val = πW.f 4 D.ambientCycle ∧ u.val = πX.f 4 Z ∧
      (topPush ℤ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℤ WP) w) =
        moduleHomologyClass (SCtop ℤ XP) u := by
  let := actualAmbientTopology x d G
  intro _ WP XP πW πX
  obtain ⟨e,c,B,P,Z,he,hc,hB,hP,hZ,hclose,hw,A,hA⟩ :=
    actual_CT04_same_primal_relative_top_transport x d G K D hz
  have hu : (XP.singularChainComplex (coef ℤ)).d 4 3 (πX.f 4 Z) = 0 := by
    have h := ConcreteCategory.congr_hom (πX.comm 4 3) Z
    change (XP.singularChainComplex (coef ℤ)).d 4 3 (πX.f 4 Z) =
      πX.f 3 ((chains X).d 4 3 Z) at h
    rw [h,hclose,map_zero]
  let w := exactTopRep WP (πW.f 4 D.ambientCycle) hw
  let u := exactTopRep XP (πX.f 4 Z) hu
  let f := TopPair.singularChainComplexMap (actualF x d G K) (coef ℤ)
  let fm := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4).map f
  let p := moduleCycleMap fm w
  refine ⟨e,c,B,P,Z,w,u,he,hc,hB,hP,hZ,hclose,rfl,rfl,?_⟩
  have hmap := moduleHomologyClass_map fm w
  change (topPush ℤ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℤ WP) w) =
    moduleHomologyClass (SCtop ℤ XP) p at hmap
  rw [hmap]
  apply (moduleHomologyClass_eq_iff _ _ _).2
  change ∃ v : (XP.singularChainComplex (coef ℤ)).X ((ComplexShape.down ℕ).prev 4),
    (XP.singularChainComplex (coef ℤ)).d ((ComplexShape.down ℕ).prev 4) 4 v =
      f.f 4 (πW.f 4 D.ambientCycle) - πX.f 4 Z
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
  refine ⟨-A,?_⟩
  change ((XP.singularChainComplex (coef ℤ)).d 5 4).hom (-A) = _
  rw [map_neg,hA]
  abel

#print axioms actual_CT04_same_primal_named_integral_hTop
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualNamedIntegralHTop
