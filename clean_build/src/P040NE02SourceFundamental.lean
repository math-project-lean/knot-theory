import P040NE02ActualGeometry
import P040CT08ActualBaseGauge
import P040CT09SelectedCoefficient
import P040OriginalXClosedSignedPairing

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

def selectedSurfaceCycle : ((awQChains (TopCat.of YS)).sc 2).g.hom.ker :=
  Classical.choose (moduleHomologyClass_surjective ((awQChains (TopCat.of YS)).sc 2)
    (CT09Packet.selectedClass x d n S))

theorem selectedSurfaceCycle_closed :
    ((awQChains (TopCat.of YS)).d 2 1).hom (selectedSurfaceCycle x d n S).val = 0 :=
  rationalKernelChain_closed (TopCat.of YS) 1 (selectedSurfaceCycle x d n S)

theorem selectedSurfaceCycle_class :
    absoluteCycleClass (TopCat.of YS) 1 (selectedSurfaceCycle x d n S).val
      (selectedSurfaceCycle_closed x d n S) = CT09Packet.selectedClass x d n S :=
  (absoluteCycleClass_kernel (TopCat.of YS) 1 (selectedSurfaceCycle x d n S)).trans
    (Classical.choose_spec (moduleHomologyClass_surjective ((awQChains (TopCat.of YS)).sc 2)
      (CT09Packet.selectedClass x d n S)))

theorem selectedSurfaceCycle_ball_positive (t : ℝ)
    (y : (TE09.actual x d n S hn D7).2.Z)
    (b : NE02.ActualDiagonalZeroBall x d n S hn D7 g D5 t y) :
    (PD06.absoluteRestriction (TopCat.of YS) 2 {y.val}).hom
      (absoluteCycleClass (TopCat.of YS) 1 (selectedSurfaceCycle x d n S).val
        (selectedSurfaceCycle_closed x d n S)) =
      chartPointClass 2 ((TE09ActualNormal.normalAtlas x d n S hn D7).chart b.val.j).base
        y.val b.property.1.1 PD04.literalPlaneTwo := by
  rw [selectedSurfaceCycle_class,PD06.ct08_absoluteRestriction_eq_point_projection]
  exact P040CT08.actual_zero_ball_base_positive x d n S hn D7 g D5 t y b

theorem selectedSurfaceSquare_ball_positive (t : ℝ)
    (y : (TE09.actual x d n S hn D7).2.Z)
    (b : NE02.ActualDiagonalZeroBall x d n S hn D7 g D5 t y) :
    (PD06.absoluteRestriction (YS × YS) 4 {(y.val,y.val)}).hom
      (absoluteShuffleClass22 (TopCat.of YS) (TopCat.of YS)
        (selectedSurfaceCycle x d n S).val (selectedSurfaceCycle x d n S).val
        (selectedSurfaceCycle_closed x d n S) (selectedSurfaceCycle_closed x d n S)) =
      chartPointClass 4 (zeroBallSourceChart x d n S hn D7 g D5 t y b) (y.val,y.val)
        (zeroBallSourceChart_mem x d n S hn D7 g D5 t y b) PD04.literalFourClass := by
  let a := ((TE09ActualNormal.normalAtlas x d n S hn D7).chart b.val.j).base
  exact absoluteShuffleClass22_positive_centered (TopCat.of YS) (TopCat.of YS)
    (selectedSurfaceCycle x d n S).val (selectedSurfaceCycle x d n S).val
    (selectedSurfaceCycle_closed x d n S) (selectedSurfaceCycle_closed x d n S)
    a y.val b.property.1.1 a y.val b.property.1.1
    (selectedSurfaceCycle_ball_positive x d n S hn D7 g D5 t y b)
    (selectedSurfaceCycle_ball_positive x d n S hn D7 g D5 t y b)


theorem absoluteFour_positive_point_transport
    {M : Type} [TopologicalSpace M] [T2Space M]
    (c : (awQChains (TopCat.of M)).homology 4) (e : OpenPartialHomeomorph M E4)
    (p q : M) (hp : p ∈ e.source) (hq : q ∈ e.source) (same : p = q)
    (positive : (PD06.absoluteRestriction M 4 {q}).hom c =
      chartPointClass 4 e q hq PD04.literalFourClass) :
    (PD06.absoluteRestriction M 4 {p}).hom c = chartPointClass 4 e p hp PD04.literalFourClass := by
  subst q
  exact positive

theorem selectedSurfaceSquare_positive (p : diagonalCoincidences x d n S hn D7 g D5) :
    (PD06.absoluteRestriction (YS × YS) 4 {p.val}).hom
      (absoluteShuffleClass22 (TopCat.of YS) (TopCat.of YS)
        (selectedSurfaceCycle x d n S).val (selectedSurfaceCycle x d n S).val
        (selectedSurfaceCycle_closed x d n S) (selectedSurfaceCycle_closed x d n S)) =
      chartPointClass 4 (diagonalTransverseChart x d n S hn D7 g D5 p).chart p.val
        (diagonalTransverseChart x d n S hn D7 g D5 p).point_source PD04.literalFourClass := by
  let y := coincidenceOldZero x d n S hn D7 g D5 p
  let r := (diagonalGraphScale x d n S hn D7 g D5).val
  let b := diagonalZeroBalls x d n S hn D7 g D5 y
  change _ = chartPointClass 4 (zeroBallSourceChart x d n S hn D7 g D5 r y b) p.val _ _
  have hp : p.val = (y.val,y.val) := coincidenceOldZero_point x d n S hn D7 g D5 p
  exact absoluteFour_positive_point_transport _ _ p.val (y.val,y.val) _
    (zeroBallSourceChart_mem x d n S hn D7 g D5 r y b) hp
    (selectedSurfaceSquare_ball_positive x d n S hn D7 g D5 r y b)

#print axioms selectedSurfaceCycle_class
#print axioms selectedSurfaceSquare_ball_positive
#print axioms selectedSurfaceSquare_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
