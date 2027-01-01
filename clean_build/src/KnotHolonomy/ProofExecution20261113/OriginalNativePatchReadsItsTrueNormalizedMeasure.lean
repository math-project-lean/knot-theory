import GeometryPhysicalMeasure
import NativeSites036
import ActualJacobian
import TwistedMatrix
import SaturatedSets
import K036RetainedPhysical
import P043SourceIncomingCanonicalReadPrefix
import P043GlobalOriginalCylinderOutgoingCoreReadback
import NeutralSpace036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P039OriginalChannelDensity P043ChannelMeasureTransport

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential



open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram SourceMetricDensityPullback

namespace KnotHolonomy.ProofExecution20261113.OriginalNativePatchReadsItsTrueNormalizedMeasure

universe u

section
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)

local notation "X" => ActualTwoCapAttachment x d S.completion
local instance : TopologicalSpace X := Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space X := actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace X := actualTwoCapAttachment_compactSpace x d S.completion
local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩

variable (Q : P026OriginalContext.C0 x d n S hn anchor)
local notation "A" => Q.D7.native
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q
private theorem chart_read (j : (A).Chart) (F : X → ℝ)
    (hc : ∀ k, ContinuousOn (F ∘ (A).projection k) ((A).domain k))
    (hSupport : ∀ p ∉ (A).projection j '' (A).domain j, F p = 0) :
    Continuous F ∧ (∫ p, F p ∂Q.mu) = ((A).order j : ℝ)⁻¹ * (∫ z in (A).domain j,
      metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Q.D8.metric.tensor j z) * F ((A).projection j z)) := by
  have hF : Continuous F := by
    rw [continuous_def]
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨j, z, hz, rfl⟩ := (A).covers p
    let W := (A).domain j ∩ (F ∘ (A).projection j) ⁻¹' U
    have hW : IsOpen W := (continuousOn_open_iff ((A).domain_open j)).mp (hc j) U hU
    have hImage : IsOpen ((A).projection j '' W) := (A).projection_open j W hW inter_subset_left
    have hzW : z ∈ W := ⟨hz, hp⟩
    refine mem_of_superset (hImage.mem_nhds (mem_image_of_mem ((A).projection j) hzW)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  refine ⟨hF, ?_⟩
  have hRestrict : (∫ p, F p ∂Q.mu) = ∫ p in (A).projection j '' (A).domain j, F p ∂Q.mu := by
    rw [← setIntegral_univ (f := F) (μ := Q.mu)]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ _) (fun p hp => hSupport p hp.2)
  have hr : ContinuousOn ((ρ) j) ((A).domain j) :=
    (P038Geometry.originalDensity_smooth x d n S anchor hn Q j).continuousOn
  have hr₀ : ∀ z ∈ (A).domain j, 0 ≤ (ρ) j z := by
    intro z hz
    exact (P038Geometry.originalDensity_pos x d n S anchor hn Q j z hz).le
  have hMap : Measure.map ((A).projection j)
      (P053.NativeChartMeasure.coordinateMeasure (A) j ((ρ) j)) =
        Q.mu.restrict ((A).projection j '' (A).domain j) := by
    k036_done P038Geometry.originalFullChart_measure x d n S anchor hn Q j
  have hTransport := P053.NativeChartMeasure.integral_of_pushforward (A) j Q.mu ((ρ) j)
    hr hr₀ hMap F hF
  refine hRestrict.trans (hTransport.trans ?_)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun ((A).domain_open j).measurableSet
  intro z hz
  have h := (Knot036.Chart.actual_jacobian x d n S anchor hn Q j z hz).2.2
  change (ρ) j z * F ((A).projection j z) = _
  rw [← h.2, h.1, mul_assoc]
  rfl

end

theorem original_native_patch_reads_its_true_normalized_measure :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (i : CC.atlas.Chart) (H : CC.Base → ℝ),
      (∀ j, ContinuousOn (H ∘ CC.atlas.projection j) (CC.atlas.domain j)) →
      (∀ p, p ∉ CC.atlas.projection i '' CC.atlas.domain i → H p = 0) →
      Integrable H CC.measure ∧ (∫ p, H p ∂CC.measure) =
        (CC.atlas.order i : ℝ)⁻¹ * (∫ z in CC.atlas.domain i,
          metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor i z) * H (CC.atlas.projection i z)) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC i H hc hs
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let _ : T2Space (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_t2Space x d S.completion
  let _ : CompactSpace CC.Base := actualTwoCapAttachment_compactSpace x d S.completion
  have h := chart_read x d n S anchor hn w.Q i H hc hs
  have hH : Continuous H := h.1
  exact ⟨hH.integrable_of_hasCompactSupport (isClosed_tsupport H).isCompact, h.2⟩

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (i : CC.atlas.Chart) (H : CC.Base → ℝ),
      (∀ j, ContinuousOn (H ∘ CC.atlas.projection j) (CC.atlas.domain j)) →
      (∀ p, p ∉ CC.atlas.projection i '' CC.atlas.domain i → H p = 0) →
      Integrable H CC.measure ∧ (∫ p, H p ∂CC.measure) =
        (CC.atlas.order i : ℝ)⁻¹ * (∫ z in CC.atlas.domain i,
          metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor i z) * H (CC.atlas.projection i z)) := original_native_patch_reads_its_true_normalized_measure.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativePatchReadsItsTrueNormalizedMeasure
