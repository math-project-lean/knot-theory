import P040NE02SourceFundamental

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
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
local notation "YS" => OriginalSigma x d G


open Geometry.GG02 SourceCapBranchedCarrier
local instance : ChartedSpace E2 YS := originalSigmaChartedSpace x d S.completion
local instance : IsManifold (𝓡 2) ∞ YS := (GP031067.actual_closed_surface_law x d n S).2.1

variable (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta)


open P040DG11 PD05 P040SigmaModel P040OriginalXGeometry P040FourOrientation
local notation "A" => TE09ActualNormal.normalAtlas x d n S hn D7
local instance : T2Space YS := GP031054.originalSigmaHausdorff x d S.completion
local instance : CompactSpace YS := (GP031067.actual_closed_surface_law x d n S).1
local instance : ChartedSpace E4 XX := (actualGP02 x d n S).ordinaryCharts
local instance : IsManifold (𝓡 4) ∞ XX := (actualGP02 x d n S).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n S).hausdorff


open DG01 DG01.RationalCap P040OriginalX


def diagonalCoincidenceFintype : Fintype (diagonalCoincidences x d n S hn D7 g D5) := by
  letI : Fintype ((TE09.actual x d n S hn D7).2.Z) :=
    (TE09.actual x d n S hn D7).2.finite_zeros.fintype
  exact Fintype.ofEquiv ((TE09.actual x d n S hn D7).2.Z)
    (diagonalCoincidencesEquiv x d n S hn D7 g D5).symm

def actualDiagonalSignedCount : ℤ :=
  letI := diagonalCoincidenceFintype x d n S hn D7 g D5
  ∑ p : diagonalCoincidences x d n S hn D7 g D5,
    (SignType.sign (LinearMap.det (diagonalTransverseChart x d n S hn D7 g D5 p).derivative.toLinearMap) : ℤ)

/-- Same sign sum indexed by the very zeros of the original TE09 normal
section, using the positive source/normal coordinate expression of b.B. -/
def actualNormalZeroSignedCount : ℤ :=
  letI : Fintype ((TE09.actual x d n S hn D7).2.Z) :=
    (TE09.actual x d n S hn D7).2.finite_zeros.fintype
  ∑ y : (TE09.actual x d n S hn D7).2.Z,
    (SignType.sign (LinearMap.det (zeroBallPositiveDerivative x d n S hn D7 g D5
      (diagonalGraphScale x d n S hn D7 g D5).val y
      (diagonalZeroBalls x d n S hn D7 g D5 y)).toLinearMap) : ℤ)

theorem actualDiagonalSignedCount_original_zeros :
    actualDiagonalSignedCount x d n S hn D7 g D5 =
      actualNormalZeroSignedCount x d n S hn D7 g D5 := by
  letI := diagonalCoincidenceFintype x d n S hn D7 g D5
  letI : Fintype ((TE09.actual x d n S hn D7).2.Z) :=
    (TE09.actual x d n S hn D7).2.finite_zeros.fintype
  exact Fintype.sum_equiv (diagonalCoincidencesEquiv x d n S hn D7 g D5) _ _ (fun _ => rfl)

variable (C : CT06Data x d n S) (D : CT09Data x d n S C)
variable (T : TopologyData d.disk) (hT : T.Conditions)

theorem actualDiagonalSignedCount_ct09 :
    actualDiagonalSignedCount x d n S hn D7 g D5 =
      NE02.ct09SelfIntersection x d n S C D T hT := by
  letI : Fintype (pairCoincidences (originalXTop x d n S)
      (surfacePairLeft (W:=TopCat.of YS) (actualCT09SigmaInX x d S.completion))
      (surfacePairRight (X:=TopCat.of YS) (diagonalGraph x d n S hn D7 g D5))) :=
    diagonalCoincidenceFintype x d n S hn D7 g D5
  let c := (selectedSurfaceCycle x d n S).val
  have hc := selectedSurfaceCycle_closed x d n S
  have hclass : absoluteCycleClass (TopCat.of YS) 1 c hc =
      (homologyCoefficientMap (TopCat.of YS) 2).hom (D.integralSurface T hT) :=
    (selectedSurfaceCycle_class x d n S).trans
      (P040CT08.integralSurface_selected x d n S C D T hT).symm
  have hi : (HomologicalComplex.homologyMap (qPush (TopCat.ofHom
      (actualCT09SigmaInX x d S.completion))) 2).hom
        (absoluteCycleClass (TopCat.of YS) 1 c hc) = originalRationalSigmaClass x d n S C D T hT := by
    rw [hclass]
    exact originalGraph_rational_class x d n S C D T hT
      (actualCT09SigmaInX x d S.completion) (ContinuousMap.Homotopy.refl _)
  have hg : (HomologicalComplex.homologyMap (qPush (TopCat.ofHom
      (diagonalGraph x d n S hn D7 g D5))) 2).hom
        (absoluteCycleClass (TopCat.of YS) 1 c hc) = originalRationalSigmaClass x d n S C D T hT := by
    rw [hclass]
    exact diagonalGraph_rational_class x d n S hn D7 g D5 C D T hT
  exact originalX_surface_signed_pairing x d n S C D T hT (TopCat.of YS) (TopCat.of YS)
    (actualCT09SigmaInX x d S.completion) (diagonalGraph x d n S hn D7 g D5)
    (diagonalTransverseChart x d n S hn D7 g D5) c c hc hc hi hg
    (selectedSurfaceSquare_positive x d n S hn D7 g D5)

include C D hT in
theorem actualDiagonalSignedCount_original_pairing :
    actualDiagonalSignedCount x d n S hn D7 g D5 = T.pairing T.surface T.surface :=
  (actualDiagonalSignedCount_ct09 x d n S hn D7 g D5 C D T hT).trans
    (NE02.ct09SelfIntersection_original x d n S C D T hT)

#print axioms actualDiagonalSignedCount_original_zeros
#print axioms actualDiagonalSignedCount_ct09
#print axioms actualDiagonalSignedCount_original_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
