import P040NE02ActualGraphClasses
import P040OriginalXSurfacePairing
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "G" => S.completion
local notation "XX" => ActualTwoCapAttachment x d G
local notation "YS" => OriginalSigma x d G


open Geometry.GG02 SourceCapBranchedCarrier
local instance : ChartedSpace E2 YS := originalSigmaChartedSpace x d S.completion
local instance : IsManifold (𝓡 2) ∞ YS := (GP031067.actual_closed_surface_law x d n S).2.1

variable (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta)


def DiagonalGraphScale : Type :=
  {r : ℝ // 0 < r ∧ r ≤ (actualGraphScale x d n S hn D7 g D5).val ∧
    ∀ t : ℝ, 0 < t → t ≤ r →
      ∃ B : ∀ y : (TE09.actual x d n S hn D7).2.Z,
        NE02.ActualDiagonalZeroBall x d n S hn D7 g D5 t y,
        (Set.univ : Set (TE09.actual x d n S hn D7).2.Z).PairwiseDisjoint (fun y =>
          NE02.actualDiagonalCenteredSource x d n S hn D7 y.val (B y).val.j ''
            Metric.closedBall (0 : E2 × E2) (B y).val.r)}

def diagonalGraphScale : DiagonalGraphScale x d n S hn D7 g D5 := by
  classical
  apply Classical.choice
  let A := actualGraphScale x d n S hn D7 g D5
  obtain ⟨r,hr,hB⟩ := NE02.actualNormalGraphDiagonal_disjointZeroBalls x d n S hn D7 g D5
  exact ⟨⟨min A.val r,lt_min A.property.1 hr,min_le_left _ _,
    fun t ht htr => hB t ht (htr.trans (min_le_right _ _))⟩⟩

def diagonalZeroBalls : ∀ y : (TE09.actual x d n S hn D7).2.Z,
    NE02.ActualDiagonalZeroBall x d n S hn D7 g D5
      (diagonalGraphScale x d n S hn D7 g D5).val y :=
  Classical.choose ((diagonalGraphScale x d n S hn D7 g D5).property.2.2
    _ (diagonalGraphScale x d n S hn D7 g D5).property.1 le_rfl)

theorem diagonalZeroBalls_disjoint :
    (Set.univ : Set (TE09.actual x d n S hn D7).2.Z).PairwiseDisjoint (fun y =>
      NE02.actualDiagonalCenteredSource x d n S hn D7 y.val
        (diagonalZeroBalls x d n S hn D7 g D5 y).val.j ''
          Metric.closedBall (0 : E2 × E2) (diagonalZeroBalls x d n S hn D7 g D5 y).val.r) :=
  Classical.choose_spec ((diagonalGraphScale x d n S hn D7 g D5).property.2.2
    _ (diagonalGraphScale x d n S hn D7 g D5).property.1 le_rfl)

theorem diagonalGraph_admitted : ∀ y : YS,
    NE02.actualNormalGraphInTube x d n S hn D7 g D5
      (diagonalGraphScale x d n S hn D7 g D5).val y :=
  (actualGraphScale x d n S hn D7 g D5).property.2.1 _
    ⟨(diagonalGraphScale x d n S hn D7 g D5).property.1.le,
      (diagonalGraphScale x d n S hn D7 g D5).property.2.1⟩

def diagonalGraph : C(YS,XX) :=
  NE02.actualScaledNormalGraphMap x d n S hn D7 g D5
    (diagonalGraphScale x d n S hn D7 g D5).val (diagonalGraph_admitted x d n S hn D7 g D5)

def diagonalGraphHomotopy : (actualCT09SigmaInX x d S.completion).Homotopy
    (diagonalGraph x d n S hn D7 g D5) := by
  let A := actualGraphScale x d n S hn D7 g D5
  let R := diagonalGraphScale x d n S hn D7 g D5
  change (NE02.actualNormalGraphInclusion x d n S).Homotopy _
  exact NE02.actualNormalGraphHomotopy x d n S hn D7 g D5 R.val R.property.1.le
    (fun t ht => A.property.2.1 t ⟨ht.1,ht.2.trans R.property.2.1⟩)

theorem diagonalGraph_hits (y z : YS) :
    diagonalGraph x d n S hn D7 g D5 y = z.val ↔
      y = z ∧ z ∈ (TE09.actual x d n S hn D7).2.zeros :=
  (actualGraphScale x d n S hn D7 g D5).property.2.2 _
    (diagonalGraphScale x d n S hn D7 g D5).property.1
    (diagonalGraphScale x d n S hn D7 g D5).property.2.1 y z

open DG01 DG01.RationalCap P040OriginalX
variable (C : CT06Data x d n S) (D : CT09Data x d n S C)

theorem diagonalGraph_integral_class (T : TopologyData d.disk) (hT : T.Conditions) :
    integralSingularHomologyMap 2 (diagonalGraph x d n S hn D7 g D5)
      (D.integralSurface T hT) = NE02.ct09SigmaClass x d n S C D T hT :=
  P040ClosedX.originalGraph_integral_class x d n S C D T hT
    (diagonalGraph x d n S hn D7 g D5) (diagonalGraphHomotopy x d n S hn D7 g D5)

theorem diagonalGraph_rational_class (T : TopologyData d.disk) (hT : T.Conditions) :
    (HomologicalComplex.homologyMap (qPush (TopCat.ofHom (diagonalGraph x d n S hn D7 g D5))) 2).hom
      ((homologyCoefficientMap (TopCat.of YS) 2).hom (D.integralSurface T hT)) =
        originalRationalSigmaClass x d n S C D T hT :=
  P040OriginalX.originalGraph_rational_class x d n S C D T hT
    (diagonalGraph x d n S hn D7 g D5) (diagonalGraphHomotopy x d n S hn D7 g D5)

#print axioms diagonalGraphScale
#print axioms diagonalZeroBalls
#print axioms diagonalGraph_hits
#print axioms diagonalGraph_integral_class
#print axioms diagonalGraph_rational_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
