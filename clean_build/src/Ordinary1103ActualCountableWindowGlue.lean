import Ordinary1103ActualWindowCover
import Ordinary1103ActualLocalMeasure
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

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

open GG09Selected1061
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

/-- Glue the exact one-window restrictions for a single fixed ordinary index.
The pair of ambient measures is constant across windows of this chart. -/
theorem selected1103_ordinary_actual_countable_window_glue (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hRet : mu.restrict (Set.range (retainedOriginalInclusion x d S.completion D.charts.beta)) =
      actualRetainedOriginalMeasureOnX x d S D.charts.beta)
    (i : Fin D.charts.finite.size) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inr ⟨q,v⟩))) :
    let O := (D.charts.chart i).projection '' (D.charts.chart i).domain
    (actualNormalizedChartGram x d n S hn g D M i).restrict O = mu.restrict O := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  intro O
  let r := (retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)).symm
  let H : E4 → ASDGeometry.Complement S.completion :=
    GG08Reentry1032.ordinary1032Parameter x d n S q v ∘ r
  let P := (D.charts.chart i).projection
  let U := (D.charts.chart i).domain
  let V := fun a : ASDGeometry.Complement S.completion => U ∩ H ⁻¹' (extChartAt (𝓡 4) a).source
  let W := fun a : ASDGeometry.Complement S.completion => P '' V a
  let Q := actualNormalizedChartGram x d n S hn g D M i
  obtain ⟨window, T, hT, _, coverW⟩ :=
    selected1103_ordinary_actual_window_cover x d n S hn g D M i q v hi
  have localEq (a : ASDGeometry.Complement S.completion) : Q.restrict (W a) = mu.restrict (W a) := by
    have wo : IsOpen (W a) := (window a).1
    have sat : U ∩ P ⁻¹' (W a) = V a := (window a).2
    have wO : W a ⊆ O := Set.image_mono (inter_subset_left : V a ⊆ U)
    apply Measure.ext
    intro A mA
    have mAW : MeasurableSet (A ∩ W a) := mA.inter wo.measurableSet
    have hWin : U ∩ P ⁻¹' (A ∩ W a) ⊆ V a := by
      intro t ht
      have inW : t ∈ U ∩ P ⁻¹' (W a) := ⟨ht.1, ht.2.2⟩
      exact sat ▸ inW
    have hMass : Q (A ∩ W a) = mu ((A ∩ W a) ∩ O) :=
      selected1103_ordinary_actual_local_measure x d n S hn hS g D M mu hRet i q v hi
        a (A ∩ W a) mAW hWin
    calc
      Q.restrict (W a) A = Q (A ∩ W a) := Measure.restrict_apply mA
      _ = mu ((A ∩ W a) ∩ O) := hMass
      _ = mu (A ∩ W a) := congrArg mu (inter_eq_left.mpr (inter_subset_right.trans wO))
      _ = mu.restrict (W a) A := (Measure.restrict_apply mA).symm
  have hUnion : Q.restrict (⋃ a ∈ T, W a) = mu.restrict (⋃ a ∈ T, W a) :=
    (Measure.restrict_biUnion_congr hT).2 (fun a _ => localEq a)
  have hc : (⋃ a ∈ T, W a) = O := coverW
  exact hc ▸ hUnion

#print axioms selected1103_ordinary_actual_countable_window_glue
end KnotHolonomy.ContractRevision20261117.SourceForward0306
