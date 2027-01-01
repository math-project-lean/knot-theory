import Outgoing1103RegularNormalizedSigma
import Outgoing1103RegularMuPatchV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809

open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983


open Geometry.GG02.Repair809 SourceCornerChartMeasure

open GG08Reentry1030

open GG08Reentry1031

/-- Exact local result for the selected original outgoing regular chart.
The original C0 tuple is an input; all geometric facts are read from the
same literal chart, rather than a newly chosen sheet window. -/
theorem outgoing1103_selected_regular_gram_mu (hn : 0 < n) (k : Circle)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (V : TopologicalSpace.Opens ClosedBall4)
    (phys : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
    (beta : ℝ) (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (original : mu = actualDirectPhysicalMeasure x d S beta nu (incomingActualPhysicalMeasure x d S hn))
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size)
    (e : SourceActualCapCyclicCover.CapCyclicComplementCover x d n)
    (hm : capCoverInclusion x d n e ∈ actual962FullPiece x d n)
    (hi : D.charts.finite.index i = Sum.inl ⟨capCoverInclusion x d n e, hm⟩) :
    actualNormalizedChartGram x d n S hn g D M i =
      mu.restrict ((D.charts.chart i).projection '' (D.charts.chart i).domain) := by
  let q : actual962FullPiece x d n := ⟨capCoverInclusion x d n e, hm⟩
  let E := (D.charts.chart i).domain
  let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
  let r := (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983.retained950NativeGauge a).symm
  let J := actual962Chart x d n hn q
  let A := r '' E
  let U := J '' A
  let F := fun z => Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
    (actual962PiecePoint x d n q z)
  let O := F '' U
  let H : E4 → CapFilledCarrier x d n := J ∘ r
  let lam : Measure E4 := (volume.restrict E).withDensity (gg09_1048GramDensity (M.metric.tensor i))
  have chart := gg11_1103_selected_regular_chart x d n S hn g D M
  rcases chart i e hm hi with
    ⟨_, hproj, hord, _, hE, _, hU, hO, hAs, _, hsubset, _, himage⟩
  have hfull : U ⊆ (actual962FullPiece x d n : Set _) := fun _ h => (hsubset h).1
  have hsheet : U ⊆ actual966Sheet x d n e := fun _ h => (hsubset h).2
  have sig : sigma.restrict U = Measure.map H lam :=
    outgoing1103_selected_regular_normalized_sigma x d n S hn k g sigma nu W V phys D M i e hm hi
  have patch : mu.restrict O = Measure.map F (sigma.restrict U) :=
    outgoing1103_regular_mu_patch x d n S hn k g sigma nu W V phys beta mu original
      e hm U hU hfull hsheet hO
  have maps : MapsTo (r : E4 → E4) E J.source := by
    intro y hy
    exact hAs ⟨y, hy, rfl⟩
  have hH : AEMeasurable H lam :=
    ((J.continuousOn.comp r.continuous.continuousOn maps).aemeasurable hE.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hcont : ContinuousOn F U :=
    (Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).continuous.comp_continuousOn
      ((actual962_piece_point_continuous x d n q).mono hfull)
  have hF : AEMeasurable F (Measure.map H lam) := by
    rw [← sig]
    exact hcont.aemeasurable hU.measurableSet
  have comp : Measure.map F (Measure.map H lam) = Measure.map (F ∘ H) lam :=
    ae1098_map_comp hH hF
  have gram : actualNormalizedChartGram x d n S hn g D M i = Measure.map (F ∘ H) lam := by
    change ((D.charts.chart i).order : ℝ≥0∞)⁻¹ • Measure.map (D.charts.chart i).projection lam = _
    rw [hord, hproj]
    simp only [Nat.cast_one, inv_one, one_smul]
    rfl
  calc
    actualNormalizedChartGram x d n S hn g D M i = Measure.map (F ∘ H) lam := gram
    _ = Measure.map F (Measure.map H lam) := comp.symm
    _ = Measure.map F (sigma.restrict U) := congrArg (Measure.map F) sig.symm
    _ = mu.restrict O := patch.symm
    _ = mu.restrict ((D.charts.chart i).projection '' (D.charts.chart i).domain) :=
      congrArg (fun B => mu.restrict B) himage.symm

#print axioms outgoing1103_selected_regular_gram_mu
end KnotHolonomy.ContractRevision20261117.SourceForward0306
