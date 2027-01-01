import P040OriginalXRationalReceiver
import P040NE02SameJetHomotopy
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

/-- A positive scale of the unchanged actual TE09 normal section, with the
same tube admission and the original zero-set equality. -/
def ActualGraphScale : Type :=
  {r : ℝ // 0 < r ∧
    (∀ t ∈ Set.Icc (0 : ℝ) r, ∀ y : YS,
      NE02.actualNormalGraphInTube x d n S hn D7 g D5 t y) ∧
    (∀ t : ℝ, 0 < t → t ≤ r → ∀ y z : YS,
      NE02.actualScaledNormalGraph x d n S hn D7 g D5 t y = z.val ↔
        y = z ∧ z ∈ (TE09.actual x d n S hn D7).2.zeros)}

/-- The existence is the revalidated original CP039 theorem. -/
def actualGraphScale : ActualGraphScale x d n S hn D7 g D5 :=
  Classical.choice (by
    obtain ⟨r,hr,hg,_,_,hits⟩ :=
      NE02.actualNormalGraph_smoothHomotopy_hits x d n S hn D7 g D5
    exact ⟨⟨r,hr,hg,hits⟩⟩)

def actualGraph : C(YS,XX) :=
  let A := actualGraphScale x d n S hn D7 g D5
  NE02.actualScaledNormalGraphMap x d n S hn D7 g D5 A.val
    (A.property.2.1 A.val ⟨A.property.1.le,le_rfl⟩)

/-- The same physical fibre-scaling homotopy supplies the homology equality;
no homotopy or equality of classes is an added premise. -/
def actualGraphHomotopy : (actualCT09SigmaInX x d S.completion).Homotopy
    (actualGraph x d n S hn D7 g D5) := by
  let A := actualGraphScale x d n S hn D7 g D5
  change (NE02.actualNormalGraphInclusion x d n S).Homotopy _
  exact NE02.actualNormalGraphHomotopy x d n S hn D7 g D5 A.val A.property.1.le A.property.2.1

theorem actualGraph_hits (y z : YS) :
    actualGraph x d n S hn D7 g D5 y = z.val ↔
      y = z ∧ z ∈ (TE09.actual x d n S hn D7).2.zeros := by
  let A := actualGraphScale x d n S hn D7 g D5
  exact A.property.2.2 A.val A.property.1 le_rfl y z

open DG01 DG01.RationalCap P040OriginalX
variable (C : CT06Data x d n S) (D : CT09Data x d n S C)

theorem actualGraph_integral_class (T : TopologyData d.disk) (hT : T.Conditions) :
    integralSingularHomologyMap 2 (actualGraph x d n S hn D7 g D5)
      (D.integralSurface T hT) = NE02.ct09SigmaClass x d n S C D T hT :=
  P040ClosedX.originalGraph_integral_class x d n S C D T hT
    (actualGraph x d n S hn D7 g D5) (actualGraphHomotopy x d n S hn D7 g D5)

theorem actualGraph_rational_class (T : TopologyData d.disk) (hT : T.Conditions) :
    (HomologicalComplex.homologyMap
      (qPush (TopCat.ofHom (actualGraph x d n S hn D7 g D5))) 2).hom
      ((homologyCoefficientMap (TopCat.of YS) 2).hom (D.integralSurface T hT)) =
        originalRationalSigmaClass x d n S C D T hT :=
  P040OriginalX.originalGraph_rational_class x d n S C D T hT
    (actualGraph x d n S hn D7 g D5) (actualGraphHomotopy x d n S hn D7 g D5)

theorem actualGraph_integral_original_pairing (T : TopologyData d.disk) (hT : T.Conditions) :
    CT06AbsoluteEvaluation.absoluteEvaluate (Xp x d G)
      ((CT06OriginalAbsoluteForgetSquare.forgetTwo (Xp x d G)).hom
        (NE02.ct09SurfaceDual x d n S C D T hT))
      (integralSingularHomologyMap 2 (actualGraph x d n S hn D7 g D5)
        (D.integralSurface T hT)) = T.pairing T.surface T.surface :=
  P040ClosedX.originalGraph_original_pairing x d n S C D T hT
    (actualGraph x d n S hn D7 g D5) (actualGraphHomotopy x d n S hn D7 g D5)

theorem actualGraph_rational_original_pairing (T : TopologyData d.disk) (hT : T.Conditions) :
    originalRationalSurfaceEvaluation x d n S C D T hT
      ((HomologicalComplex.homologyMap
        (qPush (TopCat.ofHom (actualGraph x d n S hn D7 g D5))) 2).hom
        ((homologyCoefficientMap (TopCat.of YS) 2).hom (D.integralSurface T hT))) =
          (T.pairing T.surface T.surface : ℚ) :=
  P040OriginalX.originalGraph_rational_original_pairing x d n S C D T hT
    (actualGraph x d n S hn D7 g D5) (actualGraphHomotopy x d n S hn D7 g D5)

#print axioms actualGraphScale
#print axioms actualGraphHomotopy
#print axioms actualGraph_hits
#print axioms actualGraph_integral_class
#print axioms actualGraph_rational_class
#print axioms actualGraph_integral_original_pairing
#print axioms actualGraph_rational_original_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
