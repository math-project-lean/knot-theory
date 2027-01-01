import VerticalPart036
import K036IncomingHom
import K036OutgoingHom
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
import KnotHolonomy.ProofExecution20261113.OriginalPureTwoFormTargetsLieInTheFlatCoreClosure

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async true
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

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlTwoFormEnergy

universe u

private theorem frame_energy_le (D : OriginalNativeAnalyticChannel.{0,u})
    (δ : D.TargetCore) (i : D.atlas.Chart) (z : D.atlas.Model)
    (hz : z ∈ D.atlas.domain i) :
    let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
    (1 / 2 : ℝ) * (∑ p : Fin 2 → Fin D.atlas.dimension,
      ‖δ.2.val.val i z ![F (p 0), F (p 1)]‖ ^ 2) ≤
        targetEnergy D 0 δ (D.atlas.projection i z) := by
  intro F
  rw [Knot036.Cutoff.target_zero_energy D δ i z hz]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem approximate_in_energy (D : OriginalNativeAnalyticChannel.{0,u})
    (T : D.SourceCore →ₗ[ℝ] D.TargetCore) :
    let G := Knot036.NativeGraph.graphPiece D T
    let R : D.SourceCore →ₗ[ℝ] G.Y := (targetInsertionLinear D 0).comp T
    (∀ t : D.TargetCore, t.1 = 0 →
      G.tgt t ∈ closure (Set.range R) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s : D.SourceCore, ‖G.tgt t - R s‖ < ε) →
    ∀ t : D.TargetCore, t.1 = 0 → ∀ ε : ℝ, 0 < ε → ∃ s : D.SourceCore,
      let δ := t - T s
      (∫ y, targetEnergy D 0 δ y ∂D.measure) < ε ∧
      ∀ i z, z ∈ D.atlas.domain i →
        let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
        (1 / 2 : ℝ) * (∑ p : Fin 2 → Fin D.atlas.dimension,
          ‖δ.2.val.val i z ![F (p 0), F (p 1)]‖ ^ 2) ≤
            targetEnergy D 0 δ (D.atlas.projection i z) := by
  intro G R happrox t ht ε hε
  obtain ⟨s, hs⟩ := (happrox t ht).2 (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨s, ?_, frame_energy_le D (t - T s)⟩
  have hn : ‖targetInsertionLinear D 0 (t - T s)‖ < Real.sqrt ε :=
    (congrArg (fun v : D.TargetSpace 0 => ‖v‖)
      (map_sub (targetInsertionLinear D 0) t (T s))).trans_lt hs
  exact (target_norm_sq_integral D 0 (t - T s)).symm.trans_lt
    ((Real.lt_sqrt (norm_nonneg _)).mp hn)

theorem flat_core_approximants_control_two_form_energy :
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
        (∫ y, targetEnergy CC 0 δ y ∂CC.measure) < ε ∧
        ∀ i z, z ∈ CC.atlas.domain i →
          let F := Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
          (1 / 2 : ℝ) * (∑ p : Fin 2 → Fin CC.atlas.dimension,
            ‖δ.2.val.val i z ![F (p 0), F (p 1)]‖ ^ 2) ≤
              targetEnergy CC 0 δ (CC.atlas.projection i z) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC P piece R
  have happ :=
    OriginalPureTwoFormTargetsLieInTheFlatCoreClosure.pure_two_form_targets_lie_in_the_flat_core_closure
      x d n S hS hAb pos anchor hn w hR hphi mu h3
  k036_bind (approximate_in_energy CC P) from_slots [happ]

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
        (∫ y, targetEnergy CC 0 δ y ∂CC.measure) < ε ∧
        ∀ i z, z ∈ CC.atlas.domain i →
          let F := Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
          (1 / 2 : ℝ) * (∑ p : Fin 2 → Fin CC.atlas.dimension,
            ‖δ.2.val.val i z ![F (p 0), F (p 1)]‖ ^ 2) ≤
              targetEnergy CC 0 δ (CC.atlas.projection i z) := flat_core_approximants_control_two_form_energy.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlTwoFormEnergy
