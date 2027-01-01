import Outgoing1099ActualEmbeddingV3
import Outgoing1099FullPreimageV2
import Outgoing1102SheetMeasure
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

open GG08Reentry1030 GG08Reentry1031

open Geometry.GG02.Outgoing809

/-- Restrict the original ambient measure to the image of one actual
regular sheet window. The selected chart supplies the three open/subset
fields; no saturation or degree factor is used. -/
theorem outgoing1103_regular_mu_patch (hn : 0 < n) (k : Circle)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (V : TopologicalSpace.Opens ClosedBall4)
    (phys : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
    (beta : ℝ) (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (original : mu = actualDirectPhysicalMeasure x d S beta nu (incomingActualPhysicalMeasure x d S hn))
    (e : SourceActualCapCyclicCover.CapCyclicComplementCover x d n)
    (hm : capCoverInclusion x d n e ∈ actual962FullPiece x d n)
    (U : Set (CapFilledCarrier x d n))
    (hU : IsOpen U)
    (hfull : U ⊆ (actual962FullPiece x d n : Set _))
    (hsheet : U ⊆ actual966Sheet x d n e) :
    let q : actual962FullPiece x d n := ⟨capCoverInclusion x d n e, hm⟩
    let F := fun z => Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
      (actual962PiecePoint x d n q z)
    let O := F '' U
    IsOpen O → mu.restrict O = Measure.map F (sigma.restrict U) := by
  intro q F O hO
  let inc := Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
  let l := outgoingAttachmentClosedPoint x d
  let pi := capBranchedProjection x d n
  let patch := actualMeasureOutgoing x d S.completion
  have iinc := Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion
  have emb := outgoing1099_closed_embedding x d
  have sub : O ⊆ patch := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨actual962PiecePoint x d n q z, rfl⟩
  have hp : mu.restrict patch = actualOutgoingMeasureOnX x d S.completion nu := by
    rw [original]
    exact actualDirectPhysicalMeasure_restrict_outgoing x d S beta nu (incomingActualPhysicalMeasure x d S hn)
  have rest : (mu.restrict patch).restrict O = mu.restrict O := by
    rw [Measure.restrict_restrict hO.measurableSet, Set.inter_eq_left.mpr sub]
  have hcont : ContinuousOn F U :=
    (iinc.continuous.comp_continuousOn (actual962_piece_point_continuous x d n q)).mono hfull
  have hf : AEMeasurable F (sigma.restrict U) := hcont.aemeasurable hU.measurableSet
  have mass : nu.restrict (pi '' U) = Measure.map pi (sigma.restrict U) :=
    outgoing1102_regular_sheet_measure x d n S hn k g sigma nu W V phys e U hU hsheet
  have imageO : l '' inc ⁻¹' O = pi '' U := by
    ext b
    constructor
    · rintro ⟨p, hpO, rfl⟩
      change inc p ∈ F '' U at hpO
      obtain ⟨z, hz, he⟩ := hpO
      have eq : actual962PiecePoint x d n q z = p := iinc.injective he
      refine ⟨z, hz, ?_⟩
      apply Subtype.ext
      exact (actual962_piece_point_val x d n q (hfull hz)).symm.trans
        (congrArg Subtype.val eq)
    · rintro ⟨z, hz, rfl⟩
      refine ⟨actual962PiecePoint x d n q z, ⟨z, hz, rfl⟩, ?_⟩
      apply Subtype.ext
      exact actual962_piece_point_val x d n q (hfull hz)
  rw [← rest, hp]
  apply Measure.ext
  intro B hB
  let T := l '' inc ⁻¹' B
  have hT : MeasurableSet T := emb.measurableSet_image.mpr (iinc.continuous.measurable hB)
  have cap : l '' inc ⁻¹' (B ∩ O) = T ∩ (pi '' U) := by
    rw [← imageO]
    ext b
    constructor
    · rintro ⟨p, hpB, rfl⟩
      exact ⟨⟨p, hpB.1, rfl⟩, ⟨p, hpB.2, rfl⟩⟩
    · rintro ⟨⟨p, hpb, rfl⟩, p', hpO, eq⟩
      have pe : p' = p := emb.injective eq
      exact ⟨p, ⟨hpb, pe ▸ hpO⟩, rfl⟩
  have pre : pi ⁻¹' T ∩ U = F ⁻¹' B ∩ U := by
    change capBranchedProjection x d n ⁻¹'
        (outgoingAttachmentClosedPoint x d ''
          (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion) ⁻¹' B) ∩ U =
      F ⁻¹' B ∩ U
    rw [outgoing1099_full_preimage x d n S q B]
    ext z
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hfull h.2, h.1⟩, h.2⟩⟩
  calc
    ((actualOutgoingMeasureOnX x d S.completion nu).restrict O) B
        = nu (l '' inc ⁻¹' (B ∩ O)) := by
      rw [Measure.restrict_apply hB, actualOutgoingMeasureOnX_apply]
      rfl
    _ = nu (T ∩ (pi '' U)) := congrArg nu cap
    _ = (nu.restrict (pi '' U)) T := (Measure.restrict_apply hT).symm
    _ = (Measure.map pi (sigma.restrict U)) T := congrArg (fun m : Measure ClosedBall4 => m T) mass
    _ = (sigma.restrict U) (pi ⁻¹' T) :=
      Measure.map_apply (capBranchedProjection_continuous x d n).measurable hT
    _ = (sigma.restrict U) (F ⁻¹' B) := by
      rw [Measure.restrict_apply' hU.measurableSet, Measure.restrict_apply' hU.measurableSet, pre]
    _ = (Measure.map F (sigma.restrict U)) B := (Measure.map_apply_of_aemeasurable hf hB).symm

#print axioms outgoing1103_regular_mu_patch
end KnotHolonomy.ContractRevision20261117.SourceForward0306
