import Retained1103ActualFiniteAtlasBorelRefinementV2
import Selected1061QuotientNullV2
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

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open GG08Reentry1038

open GG08Reentry1033 GG08Reentry1038

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001

/-- Finite assembly on the literal selected original atlas. This is a
conditional assembly step; the per-chart restriction premise is not proved
here. -/
theorem selected1103_actual_finite_normalized_measure_sum (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (localEq : ∀ i : Fin D.charts.finite.size,
      let O := (D.charts.chart i).projection '' (D.charts.chart i).domain
      (actualNormalizedChartGram x d n S hn g D M i).restrict O = mu.restrict O) :
    ∃ F : Fin D.charts.finite.size → Set (ActualTwoCapAttachment x d S.completion),
      (∀ i, MeasurableSet (F i)) ∧
      (∀ i, F i ⊆ (D.charts.chart i).projection '' (D.charts.chart i).domain) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (⋃ i, F i) = univ ∧
      let Q := Measure.sum (fun i => (actualNormalizedChartGram x d n S hn g D M i).restrict (F i))
      Q = mu ∧ ∀ f : ActualTwoCapAttachment x d S.completion → ℝ≥0∞,
        (∫⁻ y, f y ∂Q) = ∫⁻ y, f y ∂mu := by
  obtain ⟨F,mF,sF,dF,cF⟩ := selected1103_actual_finite_atlas_borel_refinement x d n S hn D
  refine ⟨F,mF,sF,dF,cF,?_⟩
  intro Q
  have eqR (i : Fin D.charts.finite.size) :
      (actualNormalizedChartGram x d n S hn g D M i).restrict (F i) = mu.restrict (F i) := by
    have e := congrArg (fun η : Measure (ActualTwoCapAttachment x d S.completion) =>
      η.restrict (F i)) (localEq i)
    simpa only [Measure.restrict_restrict_of_subset (sF i)] using e
  have eqQ : Q = mu := by
    apply Measure.ext
    intro B mB
    let T := fun i => B ∩ F i
    have tCover : (⋃ i, T i) = B := by
      ext y
      constructor
      · intro hy
        obtain ⟨i,hi⟩ := mem_iUnion.mp hy
        exact hi.1
      · intro hy
        have hu : y ∈ ⋃ i, F i := by
          rw [cF]
          exact mem_univ _
        obtain ⟨i,hi⟩ := mem_iUnion.mp hu
        exact mem_iUnion.mpr ⟨i,hy,hi⟩
    have tDis : Pairwise (Disjoint on T) := by
      intro i j ne
      exact Set.disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (dF i j ne) hi.2 hj.2)
    change (Measure.sum (fun i => (actualNormalizedChartGram x d n S hn g D M i).restrict (F i))) B = mu B
    rw [Measure.sum_apply _ mB]
    calc
      (∑' i, (actualNormalizedChartGram x d n S hn g D M i).restrict (F i) B) =
          ∑' i, mu (T i) := tsum_congr (fun i => by rw [eqR i, Measure.restrict_apply mB])
      _ = mu (⋃ i, T i) :=
        (MeasureTheory.measure_iUnion tDis (fun i => mB.inter (mF i))).symm
      _ = mu B := congrArg mu tCover
  exact ⟨eqQ, fun f => congrArg
    (fun η : Measure (ActualTwoCapAttachment x d S.completion) => ∫⁻ y, f y ∂η) eqQ⟩

#print axioms selected1103_actual_finite_normalized_measure_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306
