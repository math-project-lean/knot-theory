import GaugeShift
import TraceRowsDecay036
import ScaledFirst036
import KnotHolonomy.ProofExecution20261113.OriginalNativeInvariantTopReadingsAgreeOnAllLifts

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

open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram SourceMetricDensityPullback

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeInvariantTopReadingsAreContinuous

universe u

private theorem density_cont :
    Continuous (fun G : Plane →L[ℝ] Plane →L[ℝ] ℝ => metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis G) := by
  unfold metricDensity
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun G : Plane →L[ℝ] Plane →L[ℝ] ℝ => G _ _)
  exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const

private theorem continuous_of_lifts {X : Type} [TopologicalSpace X]
    (A : NativeAtlasData X) (H : X → ℝ)
    (hc : ∀ j, ContinuousOn (H ∘ A.projection j) (A.domain j)) :
    Continuous H := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨j, z, hz, rfl⟩ := A.covers p
  let W := A.domain j ∩ (H ∘ A.projection j) ⁻¹' U
  have hW : IsOpen W := (continuousOn_open_iff (A.domain_open j)).mp (hc j) U hU
  have hImage : IsOpen (A.projection j '' W) := A.projection_open j W hW inter_subset_left
  have hzW : z ∈ W := ⟨hz, hp⟩
  refine mem_of_superset (hImage.mem_nhds (mem_image_of_mem (A.projection j) hzW)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy.2

theorem native_invariant_top_readings_are_continuous :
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
      ∀ b : InvariantForm CC.atlas 4,
        let H := fun p => (b.coefficient (χ p) (z p) (F (χ p) (z p))).re
        Continuous H ∧ Integrable H CC.measure := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC F χ z hz b H
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let _ : T2Space CC.Base := actualTwoCapAttachment_t2Space x d S.completion
  let _ : CompactSpace CC.Base := actualTwoCapAttachment_compactSpace x d S.completion
  have hc : Continuous H := by
    apply continuous_of_lifts CC.atlas
    intro j
    let ρ := fun y => metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor j y)
    have h (y : CC.atlas.Model) (hy : y ∈ CC.atlas.domain j) :
        0 < ρ y ∧ ρ y * H (CC.atlas.projection j y) = (b.coefficient j y Knot036.Chart.unit).re := by
      let p := CC.atlas.projection j y
      have hl := OriginalNativeInvariantTopReadingsAgreeOnAllLifts.native_invariant_top_readings_agree_on_all_lifts
        x d n S hS hAb pos anchor hn w hR hphi mu b (χ p) j (z p) y (hz p).1 hy (hz p).2
      have hd := OriginalNativeVolumeDensityReadsTheActualFourForm.native_volume_density_reads_the_actual_four_form
        x d n S hS hAb pos anchor hn w hR hphi mu j y hy
      exact ⟨hd.1, (congrArg (ρ y * ·) hl).trans (hd.2 (b.coefficient j y))⟩
    let ev := ContinuousAlternatingMap.apply ℝ Plane ℂ Knot036.Chart.unit
    have hd := (Complex.reCLM.comp ev).continuous.comp_continuousOn (b.smooth j).continuousOn
    have hr : ContinuousOn ρ (CC.atlas.domain j) :=
      density_cont.comp_continuousOn (CC.metric.smooth j).continuousOn
    refine (hd.div hr (fun y hy => (h y hy).1.ne')).congr ?_
    intro y hy
    exact (eq_div_iff (h y hy).1.ne').mpr ((mul_comm _ _).trans (h y hy).2)
  exact ⟨hc, hc.integrable_of_hasCompactSupport (isClosed_tsupport H).isCompact⟩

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
      ∀ b : InvariantForm CC.atlas 4,
        let H := fun p => (b.coefficient (χ p) (z p) (F (χ p) (z p))).re
        Continuous H ∧ Integrable H CC.measure := native_invariant_top_readings_are_continuous.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeInvariantTopReadingsAreContinuous
