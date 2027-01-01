import Retained1103ActualFiniteSheetCP1196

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



/-- Restrict the original finite-sheet identity to an open subwindow.
At use, V is (Wphys ∩ Wnorm) ∩ H ⁻¹' e.source, with the same physical L. -/
theorem retained1103_cp1196_finite_sheet_subwindow_mass
    (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) :
    let C := D.charts.chart i
    let ρ := gg09_1048GramDensity (M.metric.tensor i)
    let σ : Measure E4 := ((volume : Measure E4).restrict C.domain).withDensity ρ
    let Q := actualNormalizedChartGram x d n S hn g D M i
    ∀ W V : Set E4, IsOpen W → IsOpen V → V ⊆ W → W ⊆ C.domain →
      InjOn C.projection W →
      Q.restrict (C.projection '' W) = Measure.map C.projection (σ.restrict W) →
      ∀ A : Set (ActualTwoCapAttachment x d S.completion), MeasurableSet A →
        Q (A ∩ C.projection '' V) = ∫⁻ t in V ∩ C.projection ⁻¹' A, ρ t := by
  intro C ρ σ Q W V oW oV hVW hWD injW finite A mA
  let B := A ∩ C.projection '' V
  let K := V ∩ C.projection ⁻¹' A
  have hVD : V ⊆ C.domain := hVW.trans hWD
  have mB : MeasurableSet B := mA.inter (C.projection_open V oV hVD).measurableSet
  have mK : MeasurableSet K := by
    let pr : V → ActualTwoCapAttachment x d S.completion := fun q => C.projection q.val
    have cpr : Continuous pr :=
      continuousOn_iff_continuous_domRestrict.mp (C.projection_continuous.mono hVD)
    have emb : MeasurableEmbedding (Subtype.val : V → E4) :=
      MeasurableEmbedding.subtype_coe oV.measurableSet
    have eq : (Subtype.val : V → E4) '' (pr ⁻¹' A) = K := by
      ext y
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.property,hq⟩
      · intro hy
        exact ⟨⟨y,hy.1⟩,hy.2,rfl⟩
    rw [← eq]
    exact emb.measurableSet_image.mpr (cpr.measurable mA)
  have hP : AEMeasurable C.projection σ :=
    (C.projection_continuous.aemeasurable C.domain_open.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hPr : AEMeasurable C.projection (σ.restrict W) :=
    hP.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hBO : B ⊆ C.projection '' W :=
    inter_subset_right.trans (image_mono hVW)
  have hCut : C.projection ⁻¹' B ∩ W = K := by
    ext t
    constructor
    · rintro ⟨⟨htA,⟨v,hv,heq⟩⟩,htW⟩
      have hvt : v = t := injW (hVW hv) htW heq
      exact ⟨hvt ▸ hv,htA⟩
    · rintro ⟨htV,htA⟩
      exact ⟨⟨htA,⟨t,htV,rfl⟩⟩,hVW htV⟩
  have hKD : K ⊆ C.domain := inter_subset_left.trans hVD
  change Q B = ∫⁻ t in K, ρ t
  calc
    Q B = (Q.restrict (C.projection '' W)) B := by
      rw [Measure.restrict_apply mB,inter_eq_left.mpr hBO]
    _ = (Measure.map C.projection (σ.restrict W)) B := by rw [finite]
    _ = σ K := by
      rw [Measure.map_apply_of_aemeasurable hPr mB,
        Measure.restrict_apply' oW.measurableSet,hCut]
    _ = ∫⁻ t in K, ρ t := by
      change (((volume : Measure E4).restrict C.domain).withDensity ρ) K = _
      rw [withDensity_apply _ mK,Measure.restrict_restrict_of_subset hKD]

#print axioms retained1103_cp1196_finite_sheet_subwindow_mass
end KnotHolonomy.ContractRevision20261117.SourceForward0306
