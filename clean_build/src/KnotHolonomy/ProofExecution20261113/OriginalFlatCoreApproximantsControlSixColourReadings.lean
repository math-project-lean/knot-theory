import VerticalPart036
import K036IncomingHom
import K036OutgoingHom
import KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy
import FullGreen036
import ScalarCohomology036
import SilentPhysicalNatural036
import ChartOrtho036
import SurfaceRegion036
import CokerTesting036
import OriginalCycles036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlTwoFormEnergy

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
open KnotHolonomy.ProofExecution20261113

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlSixColourReadings

universe u

private theorem approximate_readings (D : OriginalNativeAnalyticChannel.{0,u})
    (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint) :
    let P := Knot036.NativeGraph.plain D B
    (∀ t : D.TargetCore, t.1 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ s : D.SourceCore,
        let δ := t - P s
        (∫ y, targetEnergy D 0 δ y ∂D.measure) < ε ∧
        ∀ i z, z ∈ D.atlas.domain i →
          let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
          (1 / 2 : ℝ) * (∑ p : Fin 2 → Fin D.atlas.dimension,
            ‖δ.2.val.val i z ![F (p 0), F (p 1)]‖ ^ 2) ≤
              targetEnergy D 0 δ (D.atlas.projection i z)) →
    ∀ t : D.TargetCore, t.1 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ s : D.SourceCore,
        let δ := t - P s
        Integrable (targetEnergy D 0 δ) D.measure ∧
        (∫ y, targetEnergy D 0 δ y ∂D.measure) < ε ∧
        ∀ i z, z ∈ D.atlas.domain i →
        ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
        ∀ r s' : Fin 6 → Fin D.atlas.dimension,
          let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
          let L := fun e : D.colour i =>
            inner ℝ c (Geometry.GG37.nativeColour D.atlas D.colour D.adjoint i e)
          let A := (Knot036.Cutoff.project D.metric D.hodge i z
            (orderedCovariantTensor D.connection i (s.val i) z)).2
          let read := fun a : NativeAlternating D.atlas.dimension 2 (D.colour i) =>
            (WithLp.toLp 2 (fun j => L (a ![F (r j), F (s' j)])) : EuclideanSpace ℝ (Fin 6))
          ‖read (t.2.val.val i z) - read A‖ ^ 2 ≤ 12 * targetEnergy D 0 δ (D.atlas.projection i z) := by
  intro P happ t ht ε hε
  obtain ⟨s, hs, _⟩ := happ t ht ε hε
  refine ⟨s, targetEnergy_integrable D 0 (t - P s), hs, ?_⟩
  intro i z hz c hc r s' F L A read
  have hA : (P s).2.val.val i z = A :=
    congrArg Prod.snd (Knot036.NativeGraph.plain_read D B s i z hz)
  have hd : read (t.2.val.val i z) - read A = read ((t - P s).2.val.val i z) := by
    rw [← hA]
    ext j
    let v := ![F (r j), F (s' j)]
    change L (t.2.val.val i z v) - L ((P s).2.val.val i z v) =
      L (t.2.val.val i z v - (P s).2.val.val i z v)
    dsimp only [L]
    rw [map_sub, inner_sub_right]
  rw [hd]
  exact OriginalSixColourReadingsAreControlledByTargetEnergy.six_colour_readings_are_controlled_by_target_energy
    D (t - P s) i z hz c hc r s'

theorem flat_core_approximants_control_six_colour_readings :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let P := Knot036.NativeGraph.plain CC (clearLaws x d n S hS hAb pos anchor hn w hR hphi mu)
    let piece := Knot036.NativeGraph.graphPiece CC P
    let _R : CC.SourceCore →ₗ[ℝ] piece.Y := (targetInsertionLinear CC 0).comp P
    ∀ t : CC.TargetCore, t.1 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ s : CC.SourceCore,
        let δ := t - P s
        Integrable (targetEnergy CC 0 δ) CC.measure ∧
        (∫ y, targetEnergy CC 0 δ y ∂CC.measure) < ε ∧
        ∀ i z, z ∈ CC.atlas.domain i →
        ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
        ∀ r s' : Fin 6 → Fin CC.atlas.dimension,
          let F := Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
          let L := fun e : CC.colour i =>
            inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i e)
          let A := (Knot036.Cutoff.project CC.metric CC.hodge i z
            (orderedCovariantTensor CC.connection i (s.val i) z)).2
          let read := fun a : NativeAlternating CC.atlas.dimension 2 (CC.colour i) =>
            (WithLp.toLp 2 (fun j => L (a ![F (r j), F (s' j)])) : EuclideanSpace ℝ (Fin 6))
          ‖read (t.2.val.val i z) - read A‖ ^ 2 ≤ 12 * targetEnergy CC 0 δ (CC.atlas.projection i z) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC P piece R
  have happ :=
    OriginalFlatCoreApproximantsControlTwoFormEnergy.flat_core_approximants_control_two_form_energy
      x d n S hS hAb pos anchor hn w hR hphi mu h3
  k036_bind (approximate_readings CC (clearLaws x d n S hS hAb pos anchor hn w hR hphi mu))
    from_slots [happ]

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let P := Knot036.NativeGraph.plain CC (clearLaws x d n S hS hAb pos anchor hn w hR hphi mu)
    let piece := Knot036.NativeGraph.graphPiece CC P
    let _R : CC.SourceCore →ₗ[ℝ] piece.Y := (targetInsertionLinear CC 0).comp P
    ∀ t : CC.TargetCore, t.1 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ s : CC.SourceCore,
        let δ := t - P s
        Integrable (targetEnergy CC 0 δ) CC.measure ∧
        (∫ y, targetEnergy CC 0 δ y ∂CC.measure) < ε ∧
        ∀ i z, z ∈ CC.atlas.domain i →
        ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
        ∀ r s' : Fin 6 → Fin CC.atlas.dimension,
          let F := Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
          let L := fun e : CC.colour i =>
            inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i e)
          let A := (Knot036.Cutoff.project CC.metric CC.hodge i z
            (orderedCovariantTensor CC.connection i (s.val i) z)).2
          let read := fun a : NativeAlternating CC.atlas.dimension 2 (CC.colour i) =>
            (WithLp.toLp 2 (fun j => L (a ![F (r j), F (s' j)])) : EuclideanSpace ℝ (Fin 6))
          ‖read (t.2.val.val i z) - read A‖ ^ 2 ≤ 12 * targetEnergy CC 0 δ (CC.atlas.projection i z) := flat_core_approximants_control_six_colour_readings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlSixColourReadings
