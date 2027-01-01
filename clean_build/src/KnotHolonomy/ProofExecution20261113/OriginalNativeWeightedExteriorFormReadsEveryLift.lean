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

open Knot036.Box

open SourcePositiveMetricGram SourceMetricDensityPullback

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeWeightedExteriorFormReadsEveryLift

universe u

private def weightThree {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
    (f : M → ℝ) (hf : SmoothScalar N f) (a : InvariantForm N 3) : InvariantForm N 3 :=
  .mk (fun i z => f (N.projection i z) • a.coefficient i z)
    (fun i => (hf i).smul (a.smooth i))
    (fun i g z hz => by
      rw [N.deck_projection i g z hz, ← a.deck_invariant i g z hz]
      rfl)
    (fun α z hz => by
      rw [N.arrow_projection α z hz, ← a.arrow_invariant α z hz]
      rfl)

theorem native_weighted_exterior_form_reads_every_lift :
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
        ∀ f : CC.Base → ℝ, SmoothScalar CC.atlas f →
        let g := fun (j : CC.atlas.Chart) y => f (CC.atlas.projection j y) • a.coefficient j y
        let H := fun p => (extDeriv (g (χ p)) (z p) (F (χ p) (z p))).re
        ∀ j y, y ∈ CC.atlas.domain j →
          metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor j y) * H (CC.atlas.projection j y) =
            (extDeriv (g j) y Knot036.Chart.unit).re := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC F χ z hz a f hf g H j y hy
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let b := derivForm (weightThree f hf a)
  let p := CC.atlas.projection j y
  have hl := OriginalNativeInvariantTopReadingsAgreeOnAllLifts.native_invariant_top_readings_agree_on_all_lifts
    x d n S hS hAb pos anchor hn w hR hphi mu b (χ p) j (z p) y (hz p).1 hy (hz p).2
  have hd := OriginalNativeVolumeDensityReadsTheActualFourForm.native_volume_density_reads_the_actual_four_form
    x d n S hS hAb pos anchor hn w hR hphi mu j y hy
  exact (congrArg (fun t => metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor j y) * t) hl).trans
    (hd.2 (b.coefficient j y))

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
        ∀ f : CC.Base → ℝ, SmoothScalar CC.atlas f →
        let g := fun (j : CC.atlas.Chart) y => f (CC.atlas.projection j y) • a.coefficient j y
        let H := fun p => (extDeriv (g (χ p)) (z p) (F (χ p) (z p))).re
        ∀ j y, y ∈ CC.atlas.domain j →
          metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor j y) * H (CC.atlas.projection j y) =
            (extDeriv (g j) y Knot036.Chart.unit).re := native_weighted_exterior_form_reads_every_lift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeWeightedExteriorFormReadsEveryLift
