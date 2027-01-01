import Ordinary1103ActualSelectedPostedComap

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


local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open scoped ENNReal
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩

/-- The actual ambient measure readback for one selected ordinary chart.
No indexed chart measure, Jacobian, or generalized ambient measure is used. -/
theorem selected1103_ordinary_actual_ambient_measure (hn : 0 < n)
    (D : GG07Data x d n S hn)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hRet : mu.restrict (Set.range (retainedOriginalInclusion x d S.completion D.charts.beta)) =
      actualRetainedOriginalMeasureOnX x d S D.charts.beta)
    (i : Fin D.charts.finite.size) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inr ⟨q,v⟩))) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := S.completion.ambientT2
    let r := (retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)).symm
    let H : E4 → ASDGeometry.Complement S.completion := GG08Reentry1032.ordinary1032Parameter x d n S q v ∘ r
    let P := (D.charts.chart i).projection
    let U := (D.charts.chart i).domain
    ∀ A : Set (ActualTwoCapAttachment x d S.completion), MeasurableSet A →
      let K := U ∩ P ⁻¹' A
      MeasurableSet (H '' K) → mu (A ∩ (P '' U)) = S.measure (H '' K) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  intro _ambientCharts _ambientManifold _ambientT2 r H P U A mA K mHK
  let I := retainedOriginalInclusion x d S.completion D.charts.beta
  let inc : ASDGeometry.Complement S.completion → Completion.Ambient d.disk := Subtype.val
  have posted : P '' K = A ∩ (P '' U) := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht.2,⟨t,ht.1,rfl⟩⟩
    · rintro ⟨hy,⟨t,ht,rfl⟩⟩
      exact ⟨t,⟨ht,hy⟩,rfl⟩
  have oU : IsOpen U := (D.charts.chart i).domain_open
  have mPost : MeasurableSet (P '' K) := by
    rw [posted]
    exact mA.inter ((D.charts.chart i).projection_open U oU (fun _ h => h)).measurableSet
  have incOpen : IsOpenEmbedding inc :=
    S.completion.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  have incEmb : MeasurableEmbedding inc := incOpen.measurableEmbedding
  have mAmbient : MeasurableSet (inc '' (H '' K)) := incEmb.measurableSet_image.mpr mHK
  have incPre : inc ⁻¹' (inc '' (H '' K)) = H '' K := by
    ext y
    constructor
    · rintro ⟨z,hz,eq⟩
      exact (Subtype.val_injective eq) ▸ hz
    · intro hy
      exact ⟨y,hy,rfl⟩
  obtain ⟨rangePost, ambientPost⟩ := selected1103_ordinary_actual_posted_comap x d n S hn D i q v hi
    K inter_subset_left
  rw [← posted]
  calc
    mu (P '' K) = (mu.restrict (Set.range I)) (P '' K) := by
      rw [Measure.restrict_apply mPost, inter_eq_left.mpr rangePost]
    _ = actualRetainedOriginalMeasureOnX x d S D.charts.beta (P '' K) :=
      congrArg (fun m : Measure (ActualTwoCapAttachment x d S.completion) => m (P '' K)) hRet
    _ = _root_.KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001.originalAmbientPhysicalMeasure S
        (retainedOriginalAmbientPoint x d S.completion D.charts.beta '' (I ⁻¹' (P '' K))) :=
      actualRetainedOriginalMeasureOnX_apply x d S D.charts.beta (P '' K)
    _ = _root_.KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001.originalAmbientPhysicalMeasure S (inc '' (H '' K)) :=
      congrArg (_root_.KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001.originalAmbientPhysicalMeasure S) ambientPost
    _ = S.measure (inc ⁻¹' (inc '' (H '' K))) :=
      _root_.KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001.originalAmbientPhysicalMeasure_apply S _ mAmbient
    _ = S.measure (H '' K) := congrArg S.measure incPre

#print axioms selected1103_ordinary_actual_ambient_measure
end KnotHolonomy.ContractRevision20261117.SourceForward0306
