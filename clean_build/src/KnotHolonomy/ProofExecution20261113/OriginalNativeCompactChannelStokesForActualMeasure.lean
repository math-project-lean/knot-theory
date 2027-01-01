import FlatSourceDeckObservation036
import NeutralOp036
import RecoverSource036
import PhysicalMixed
import CapClosedOutside
import IncomingCapGap
import EraseActual
import RecoverTarget036
import KnotHolonomy.ProofExecution20261113.OriginalNativeExteriorIntegralFollowsFromLocalReadings
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeightedExteriorFormReadsEveryLift
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeightedExteriorReadingsHaveZeroIntegral
import SheetOrbit036
import FoldSheet036
import ClearSheet036
import TwoCurlRows036
import RowsIntegrable036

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
open Knot036.Chart Knot036.Trivial Knot036.Clear Knot036.Coh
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

open OX07 SC24 SC22R1 SC25 Knot036.Forms Knot036.Pairing

open Knot036.Box

open SourcePositiveMetricGram SourceMetricDensityPullback

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactChannelStokesForActualMeasure

universe u

private theorem chart_cover {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) :
    ∀ p, ∃ i, p ∈ N.projection i '' N.domain i := by
  intro p
  obtain ⟨i, z, hz, hp⟩ := N.covers p
  exact ⟨i, z, hz, hp⟩

theorem native_compact_channel_stokes_for_actual_measure :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let F (i : CC.atlas.Chart) (z : CC.atlas.Model) := fun a : Fin 4 =>
      Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z (Fin.cast CC.dimension_four.symm a)
    ∀ (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model),
      (∀ p, z p ∈ CC.atlas.domain (χ p) ∧ CC.atlas.projection (χ p) (z p) = p) →
      ∀ a : InvariantForm CC.atlas 3,
        let h := fun p => ((derivForm a).coefficient (χ p) (z p) (F (χ p) (z p))).re
        Integrable h CC.measure ∧ (∫ p, h p ∂CC.measure) = 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC F χ z hz a h
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let _ : T2Space CC.Base := actualTwoCapAttachment_t2Space x d S.completion
  let _ : CompactSpace CC.Base := actualTwoCapAttachment_compactSpace x d S.completion
  let U (i : CC.atlas.Chart) := CC.atlas.projection i '' CC.atlas.domain i
  have ho : ∀ i, IsOpen (U i) := fun i =>
    CC.atlas.projection_open i _ (CC.atlas.domain_open i) (Set.Subset.refl _)
  refine OriginalNativeExteriorIntegralFollowsFromLocalReadings.native_exterior_integral_follows_from_local_readings
    CC.Base CC.atlas CC.atlasLaws U ho (chart_cover CC.atlas) CC.measure χ z
    (fun p => (hz p).1) (fun p => F (χ p) (z p)) a ?_
  intro i f hf hs
  exact OriginalNativeWeightedExteriorReadingsHaveZeroIntegral.original_native_weighted_exterior_readings_have_zero_integral
    x d n S hS hAb pos anchor hn w hR hphi mu i f hf hs a _
    (OriginalNativeWeightedExteriorFormReadsEveryLift.native_weighted_exterior_form_reads_every_lift
      x d n S hS hAb pos anchor hn w hR hphi mu χ z hz a f hf)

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
    let F (i : CC.atlas.Chart) (z : CC.atlas.Model) := fun a : Fin 4 =>
      Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z (Fin.cast CC.dimension_four.symm a)
    ∀ (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model),
      (∀ p, z p ∈ CC.atlas.domain (χ p) ∧ CC.atlas.projection (χ p) (z p) = p) →
      ∀ a : InvariantForm CC.atlas 3,
        let h := fun p => ((derivForm a).coefficient (χ p) (z p) (F (χ p) (z p))).re
        Integrable h CC.measure ∧ (∫ p, h p ∂CC.measure) = 0 := native_compact_channel_stokes_for_actual_measure.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactChannelStokesForActualMeasure
