import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG08
import Selected1048ActualGramAxisV2
import Mathlib.MeasureTheory.Measure.WithDensity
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

open GG08Reentry1032 GG09Selected1061
open Geometry.GG02.NormalizedFamily809
open scoped ENNReal

/-- Normalize the literal actual selected ordinary chart on a Borel set.
This leaves the ambient Jacobian comparison as a separate downstream unit. -/
theorem selected1103_ordinary_actual_native_mass (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inr ⟨q,v⟩))) :
    let U := (D.charts.chart i).domain
    ∀ A : Set (ActualTwoCapAttachment x d S.completion), MeasurableSet A →
      let K := U ∩ (D.charts.chart i).projection ⁻¹' A
      actualNormalizedChartGram x d n S hn g D M i A =
        ∫⁻ t : E4 in K, gg09_1048GramDensity (M.metric.tensor i) t := by
  intro U A mA K
  let C := D.charts.chart i
  have ci : C = retained809OrdinaryNormalizedChart x d n S D.charts.beta q v := by
    simp only [C, GG06Data.chart,hi,normalized809Family]
  have horder : C.order = 1 := by
    calc
      C.order = (retained809OrdinaryNormalizedChart x d n S D.charts.beta q v).order := by rw [ci]
      _ = 1 := rfl
  have oU : IsOpen U := C.domain_open
  let pr : U → ActualTwoCapAttachment x d S.completion := fun t => C.projection t.val
  have mK : MeasurableSet K := by
    have pc : Continuous pr := continuousOn_iff_continuous_domRestrict.mp C.projection_continuous
    have pe : MeasurableEmbedding (Subtype.val : U → E4) :=
      MeasurableEmbedding.subtype_coe oU.measurableSet
    have hpre : (Subtype.val : U → E4) '' (pr ⁻¹' A) = K := by
      ext t
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.property,hp⟩
      · intro ht
        exact ⟨⟨t,ht.1⟩,ht.2,rfl⟩
    rw [← hpre]
    exact pe.measurableSet_image.mpr (pc.measurable mA)
  let ρ : E4 → ℝ≥0∞ := gg09_1048GramDensity (M.metric.tensor i)
  let lam := ((volume : Measure E4).restrict U).withDensity ρ
  have hp : AEMeasurable C.projection lam :=
    (C.projection_continuous.aemeasurable oU.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have mass : actualNormalizedChartGram x d n S hn g D M i A = ∫⁻ t : E4 in K, ρ t := by
    change ((C.order : ℝ≥0∞)⁻¹ • Measure.map C.projection lam) A = _
    rw [horder]
    simp only [Nat.cast_one, inv_one, one_smul]
    rw [Measure.map_apply_of_aemeasurable hp mA]
    change ((volume.restrict U).withDensity ρ) (C.projection ⁻¹' A) = _
    rw [← restrict_withDensity oU.measurableSet, Measure.restrict_apply' oU.measurableSet,
      inter_comm (C.projection ⁻¹' A)]
    exact withDensity_apply _ mK
  exact mass

#print axioms selected1103_ordinary_actual_native_mass
end KnotHolonomy.ContractRevision20261117.SourceForward0306
