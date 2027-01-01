import Ordinary1103ActualSelectedAmbientMeasureV2
import Ordinary1103ActualGeometricTwoSlotsV2
import Ordinary1103ActualGramMassChangeVariablesV2
import Ordinary1103ActualNativeMass
import Ordinary1103ActualCoordinatePhysicalMass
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

/-- Ordinary actual selected local mass on one literal ambient coordinate
window, comparing the original selected chart measure to the same physical μ. -/
theorem selected1103_ordinary_actual_local_measure (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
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
    ∀ (a : ASDGeometry.Complement S.completion)
      (A : Set (ActualTwoCapAttachment x d S.completion)), MeasurableSet A →
      let e := extChartAt (𝓡 4) a
      let K := U ∩ P ⁻¹' A
      K ⊆ U ∩ H ⁻¹' e.source →
        actualNormalizedChartGram x d n S hn g D M i A = mu (A ∩ (P '' U)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  intro _ambientCharts _ambientManifold _ambientT2 r H P U a A mA e K hKV
  let φ : E4 → E4 := e ∘ H
  let B := φ '' K
  have oU : IsOpen U := (D.charts.chart i).domain_open
  let pr : U → ActualTwoCapAttachment x d S.completion := fun t => P t.val
  have mK : MeasurableSet K := by
    have pc : Continuous pr := continuousOn_iff_continuous_domRestrict.mp
      (D.charts.chart i).projection_continuous
    have pe : MeasurableEmbedding (Subtype.val : U → E4) :=
      MeasurableEmbedding.subtype_coe oU.measurableSet
    have hpre : (Subtype.val : U → E4) '' (pr ⁻¹' A) = K := by
      ext t
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, hz⟩
      · intro ht
        exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
    rw [← hpre]
    exact pe.measurableSet_image.mpr (pc.measurable mA)
  obtain ⟨hH, injH, _⟩ :=
    selected1103_ordinary_actual_geometric_two_slots x d n S hn g D M i q v hi
  have hKU : K ⊆ U := fun _ ht => (hKV ht).1
  have mHK : MeasurableSet (H '' K) :=
    mK.image_of_continuousOn_injOn (hH.continuousOn.mono hKU) (injH.mono hKU)
  have smoothE : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a) (extChartAt (𝓡 4) a).source
    simp only [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)
  have cφ : ContinuousOn φ K :=
    smoothE.continuousOn.comp (hH.continuousOn.mono hKU) (fun _ ht => (hKV ht).2)
  have injφ : InjOn φ K := by
    intro t ht z hz eq
    have hte := hKV ht
    have hze := hKV hz
    have eEq : e (H t) = e (H z) := eq
    exact injH hte.1 hze.1 ((e.left_inv hte.2).symm.trans
      ((congrArg (fun y : E4 => e.symm y) eEq).trans (e.left_inv hze.2)))
  have mB : MeasurableSet B := mK.image_of_continuousOn_injOn cφ injφ
  have Bt : B ⊆ e.target := by
    rintro _ ⟨t, ht, rfl⟩
    exact e.map_source (hKV ht).2
  have hSet : H '' K = e ⁻¹' B ∩ e.source := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, (hKV ht).2⟩
    · rintro ⟨⟨t, ht, eq⟩, hy⟩
      exact ⟨t, ht, (e.left_inv (hKV ht).2).symm.trans
        ((congrArg (fun w : E4 => e.symm w) eq).trans (e.left_inv hy))⟩
  let density : E4 → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt
    (ASDGeometry.chartMetricGram S.completion S.metricData.metric a y).det)
  calc
    actualNormalizedChartGram x d n S hn g D M i A =
        ∫⁻ t : E4 in K, gg09_1048GramDensity (M.metric.tensor i) t :=
      selected1103_ordinary_actual_native_mass x d n S hn g D M i q v hi A mA
    _ = ∫⁻ y : E4 in B, density y :=
      selected1103_ordinary_actual_gram_mass_change_variables x d n S hn g D M i q v hi a K mK hKV
    _ = S.measure (e ⁻¹' B ∩ e.source) :=
      (selected1103_actual_coordinate_physical_mass x d n S hS a B mB Bt).symm
    _ = S.measure (H '' K) := congrArg S.measure hSet.symm
    _ = mu (A ∩ (P '' U)) :=
      (selected1103_ordinary_actual_ambient_measure x d n S hn D mu hRet i q v hi A mA mHK).symm

#print axioms selected1103_ordinary_actual_local_measure
end KnotHolonomy.ContractRevision20261117.SourceForward0306
