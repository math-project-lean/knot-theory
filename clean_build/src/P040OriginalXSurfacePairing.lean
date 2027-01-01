import P040OriginalXCapCoefficient
import P040OriginalXAmbientPairing
import P040RationalKernelRepresentatives

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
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

open CT09ActualPrismAbsoluteChain CT01OriginalCT08SelectedClockReceiver
open CT01ActualOutgoingAbsCoordinate
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open CT09SelectedNamedAbsoluteClass
open CT06IntersectionPreservation CT06OriginalCapNaturality CT06NativeCapHomology
open CT06LiteralGlobalPaddingHomotopy CT06ActualIsomorphisms
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "G" => S.completion
local notation "XX" => ActualTwoCapAttachment x d G
local notation "Y" => TopCat.of XX
open DG01 DG01.RationalCap P040DG11 P040OriginalXGeometry TE03.PureAW
variable (C : CT06Data x d n S) (D : CT09Data x d n S C)
variable (T : TopologyData d.disk) (hT : T.Conditions)

/-- The exact original-X ambient diagonal Thom evaluates on the actual
CT09 surface classes to its unchanged integral self-intersection. -/
theorem originalXAmbientThom_surface_pairing
    (c e : (awQChains Y).X 2)
    (hc : ((awQChains Y).d 2 1).hom c = 0) (he : ((awQChains Y).d 2 1).hom e = 0)
    (hcSig : absoluteCycleClass Y 1 c hc = originalRationalSigmaClass x d n S C D T hT)
    (heSig : absoluteCycleClass Y 1 e he = originalRationalSigmaClass x d n S C D T hT) :
    originalXAmbientThomEvaluation x d n S
      ((PD06.absoluteRestriction (Y × Y) 4 (actualDiagonal (X:=Y))).hom
        (absoluteShuffleClass22 Y Y c e hc he)) =
      (NE02.ct09SelfIntersection x d n S C D T hT : ℚ) := by
  obtain ⟨a,z,b,ha,hz,hb,hbSig⟩ := originalRationalSurfaceDual_cap_representatives x d n S C D T hT
  have ha0 := rationalCocycleRepresentative_closed Y a
  have hz0 := rationalKernelChain_closed Y 3 z
  have hzF : absoluteCycleClass Y 3 z.val hz0 = originalRationalPositiveClass x d n S :=
    (absoluteCycleClass_kernel Y 3 z).trans hz
  have hbC : absoluteCycleClass Y 1 b.val (rationalKernelChain_closed Y 1 b) =
      originalRationalSigmaClass x d n S C D T hT := (absoluteCycleClass_kernel Y 1 b).trans hbSig
  have hcap : absoluteCycleClass Y 1 ((rationalAWChains Y 2 2 a.val).hom z.val)
      (Absolute.cap22_cycle Y a.val ha0 z.val hz0) = originalRationalSigmaClass x d n S C D T hT := by
    simpa only [hb] using hbC
  let cap := (rationalAWChains Y 2 2 (normalizedTwo _ a.val)).hom z.val
  have hcap0 : ((awQChains Y).d 2 1).hom cap = 0 :=
    Absolute.cap22_cycle Y _ (normalizedTwo_closed _ a.val ha0) z.val hz0
  have hcapSig : absoluteCycleClass Y 1 cap hcap0 = originalRationalSigmaClass x d n S C D T hT :=
    (normalizedCap_sameClass Y a.val ha0 z.val hz0).trans hcap
  have h₁ := absoluteShuffleClass22_left Y Y cap c cap hcap0 hc hcap0 (hcapSig.trans hcSig.symm)
  have h₂ := absoluteShuffleClass22_right Y Y c cap e hc hcap0 he (hcapSig.trans heSig.symm)
  have hp := originalXAmbientThom_dualCapClasses x d n S T hT
    a.val a.val ha0 ha0 z.val z.val hz0 hz0 hzF hzF
  change originalXAmbientThomEvaluation x d n S
    ((PD06.absoluteRestriction (Y × Y) 4 (actualDiagonal (X:=Y))).hom
      (absoluteShuffleClass22 Y Y cap cap hcap0 hcap0)) = _ at hp
  rw [h₁,h₂] at hp
  refine hp.trans ?_
  have hev : ((rationalCup Y 2 2 a.val a.val).hom z.val).down =
      rationalCocycleRepresentativeEvaluation Y a (moduleHomologyClass ((awQChains Y).sc 2) b) := by
    unfold rationalCocycleRepresentativeEvaluation
    change _ = ((cocycleEvaluation (C:=awQChains Y) (V:=coeff) 2 a.val ha0).hom
      (moduleHomologyClass ((awQChains Y).sc 2) b)).down
    rw [cocycleEvaluation_moduleClass,hb]
    rfl
  rw [hbSig] at hev
  have heval := ct06RationalEvaluation_ofRepresentative (Xp x d G)
    (NE02.ct09SurfaceDual x d n S C D T hT) a ha
  have hs : rationalCocycleRepresentativeEvaluation Y a
      (originalRationalSigmaClass x d n S C D T hT) =
    originalRationalSurfaceEvaluation x d n S C D T hT
      (originalRationalSigmaClass x d n S C D T hT) :=
    congrArg (fun f => f (originalRationalSigmaClass x d n S C D T hT)) heval
  exact hev.trans (hs.trans (originalRationalSelfIntersection x d n S C D T hT))

theorem originalXAmbientThom_surface_original_pairing
    (c e : (awQChains Y).X 2)
    (hc : ((awQChains Y).d 2 1).hom c = 0) (he : ((awQChains Y).d 2 1).hom e = 0)
    (hcSig : absoluteCycleClass Y 1 c hc = originalRationalSigmaClass x d n S C D T hT)
    (heSig : absoluteCycleClass Y 1 e he = originalRationalSigmaClass x d n S C D T hT) :
    originalXAmbientThomEvaluation x d n S
      ((PD06.absoluteRestriction (Y × Y) 4 (actualDiagonal (X:=Y))).hom
        (absoluteShuffleClass22 Y Y c e hc he)) = (T.pairing T.surface T.surface : ℚ) := by
  rw [originalXAmbientThom_surface_pairing x d n S C D T hT c e hc he hcSig heSig,
    NE02.ct09SelfIntersection_original]

#print axioms originalXAmbientThom_surface_pairing
#print axioms originalXAmbientThom_surface_original_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
