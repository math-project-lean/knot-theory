import Retained1103ActualLocalChartMeasureCP1196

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

/-- Glue only the off-divisor part of one fixed chart and one fixed measure pair.
The input is exactly the original pointwise same-V result. -/
theorem retained1103_cp1196_actual_regular_chart_glue
    (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (μ : Measure (ActualTwoCapAttachment x d S.completion))
    (i : Fin D.charts.finite.size) :
    let C := D.charts.chart i
    let Q := actualNormalizedChartGram x d n S hn g D M i
    let Δ := actualTwoCapDivisor x d S.completion
    (∀ z ∈ C.domain, C.projection z ∉ Δ →
      ∃ V : Set E4, IsOpen V ∧ z ∈ V ∧ V ⊆ C.domain ∧
        (∀ t ∈ V, C.projection t ∉ Δ) ∧
        Q.restrict (C.projection '' V) = μ.restrict (C.projection '' V)) →
    Q.restrict (C.projection '' C.domain \ Δ) =
      μ.restrict (C.projection '' C.domain \ Δ) := by
  classical
  intro C Q Δ pointwise
  let B : Set E4 := C.domain \ C.projection ⁻¹' Δ
  have win (z : E4) (hz : z ∈ B) :
      ∃ V : Set E4, IsOpen V ∧ z ∈ V ∧ V ⊆ B ∧
        Q.restrict (C.projection '' V) = μ.restrict (C.projection '' V) := by
    obtain ⟨V,oV,zV,hVD,hreg,heq⟩  := pointwise z hz.1 hz.2
    exact ⟨V,oV,zV,fun t ht => ⟨hVD ht,hreg t ht⟩,heq⟩
  let V (z : E4) : Set E4 := if hz : z ∈ B then Classical.choose (win z hz) else ∅
  have prop (z : E4) (hz : z ∈ B) :
      IsOpen (V z) ∧ z ∈ V z ∧ V z ⊆ B ∧
        Q.restrict (C.projection '' V z) = μ.restrict (C.projection '' V z) := by
    simpa only [V,dite_eq_left hz] using Classical.choose_spec (win z hz)
  have hN (z : E4) (hz : z ∈ B) : V z ∈ 𝓝[B] z :=
    nhdsWithin_le_nhds ((prop z hz).1.mem_nhds (prop z hz).2.1)
  obtain ⟨T,hTB,cT,hcover⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin hN
  have union : (⋃ z ∈ T, C.projection '' V z) = C.projection '' C.domain \ Δ := by
    ext y
    constructor
    · intro h
      simp only [mem_iUnion] at h
      obtain ⟨z,hz,t,ht,rfl⟩ := h
      have tB : t ∈ B := (prop z (hTB hz)).2.2.1 ht
      exact ⟨⟨t,tB.1,rfl⟩,tB.2⟩
    · rintro ⟨⟨t,ht,rfl⟩,htreg⟩
      have hz : t ∈ ⋃ z ∈ T, V z := hcover ⟨ht,htreg⟩
      simp only [mem_iUnion] at hz ⊢
      obtain ⟨z,hz,hV⟩ := hz
      exact ⟨z,hz,t,hV,rfl⟩
  rw [← union]
  exact (Measure.restrict_biUnion_congr cT).2 (fun z hz => (prop z (hTB hz)).2.2.2)

#print axioms retained1103_cp1196_actual_regular_chart_glue
end KnotHolonomy.ContractRevision20261117.SourceForward0306
