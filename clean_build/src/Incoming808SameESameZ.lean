import Incoming808FullImageInverses
import Incoming808InverseDeckV3
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam IncomingNativeFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001

def Incoming808FullConclusion {a : axisPlane} {ρ : ℝ}
    (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n)) : Prop :=
    (IsOpenEmbedding Z ∧ IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (Z q))) ∧
    Full808InversePair x d n Z ∧
    (∀ q,(Z (full779_positive n q)).val.1=(Z q).val.1 ∧
      (Z (full779_positive n q)).val.2=nativeNormalRotation (deckRoot n) (Z q).val.2) ∧
    (∀ (q : axisBox a ρ) (j : ℕ),incoming773LiftPoint x d n (Z ((full779_positive n)^[j] q))=
      (incomingMetricDeck n 1)^[j] (incoming773LiftPoint x d n (Z q))) ∧
    (∀ q : axisBox a ρ,(full779_positive n)^[n] q=q) ∧
    (∀ q : axisBox a ρ,full779_positive n ((full779_positive n)^[n-1] q)=q ∧
      (full779_positive n)^[n-1] (full779_positive n q)=q) ∧
    (∀ q : axisBox a ρ,incoming773LiftPoint x d n (Z ((full779_positive n)^[n-1] q))=
      incomingMetricDeck n (-1) (incoming773LiftPoint x d n (Z q)))

theorem incoming808_same_E_same_Z (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {r ρ : ℝ} (hρ : ρ≤r)
    {U : Set (IncomingNativeFilledSeam x d n)} (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (post : ∀ q,originalCollarAmbient x d S.completion false (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (axis : ∀ q,(Z q).val.2=0 ↔ q.2.val=0)
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart)
    (inj : Injective Z)
    (deck : ∀ q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧
      (E (origPositive n q)).val.val.2=nativeNormalRotation (deckRoot n) (E q).val.val.2) :
    Incoming808FullConclusion x d n Z := by
  have dd := incoming808_full_deck x d n hρ E Z agree axis deck
  have ii := incoming808_full_upstream_iterate x d n Z dd
  have emb := incoming808_full_extension_openEmbeddings x d n S hn p hρ hU E Z agree post source inj ii
  have inv := incoming808_full_inverse_deck x d n hn Z inj ii
  exact ⟨emb,incoming808_full_image_inverses x d n Z emb,dd,ii,inv⟩
#print axioms incoming808_same_E_same_Z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
