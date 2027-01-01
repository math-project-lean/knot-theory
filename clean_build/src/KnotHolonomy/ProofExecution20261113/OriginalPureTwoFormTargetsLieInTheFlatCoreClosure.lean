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
import KnotHolonomy.ProofExecution20261113.OriginalPureTwoFormTargetsPassEveryFlatCoreTest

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPureTwoFormTargetsLieInTheFlatCoreClosure

universe u

open scoped InnerProductSpace

private theorem approximate_of_annihilator {X Y : Type*}
    [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (R : X →ₗ[ℝ] Y) (y : Y)
    (htest : ∀ v : Y, (∀ s : X, inner ℝ v (R s) = 0) → inner ℝ v y = 0) :
    y ∈ closure (Set.range R) ∧ ∀ ε : ℝ, 0 < ε → ∃ s : X, ‖y - R s‖ < ε := by
  let U : Submodule ℝ Y := LinearMap.range R
  have hd : y ∈ Uᗮᗮ := by
    apply ((Uᗮ).mem_orthogonal y).mpr
    intro v hv
    exact htest v (fun s => (U.mem_orthogonal' v).mp hv (R s) ⟨s, rfl⟩)
  rw [U.orthogonal_orthogonal_eq_closure] at hd
  have hc : y ∈ closure (Set.range R) := hd
  refine ⟨hc, ?_⟩
  intro ε hε
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := Metric.mem_closure_iff.mp hc ε hε
  exact ⟨s, by rwa [dist_eq_norm] at hs⟩

private theorem approximate_pure_target (D : OriginalNativeAnalyticChannel.{0,u})
    (T : D.SourceCore →ₗ[ℝ] D.TargetCore) :
    let G := Knot036.NativeGraph.graphPiece D T
    let R : D.SourceCore →ₗ[ℝ] G.Y := (targetInsertionLinear D 0).comp T
    (∀ t : D.TargetCore, t.1 = 0 →
      ∀ v : G.Y, (∀ s : D.SourceCore, inner ℝ v (R s) = 0) → inner ℝ v (G.tgt t) = 0) →
    ∀ t : D.TargetCore, t.1 = 0 →
      G.tgt t ∈ closure (Set.range R) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s : D.SourceCore, ‖G.tgt t - R s‖ < ε := by
  intro G R test t ht
  exact approximate_of_annihilator R (G.tgt t) (test t ht)

theorem pure_two_form_targets_lie_in_the_flat_core_closure :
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
    let R : CC.SourceCore →ₗ[ℝ] piece.Y := (targetInsertionLinear CC 0).comp P
    ∀ t : CC.TargetCore, t.1 = 0 →
      piece.tgt t ∈ closure (Set.range R) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s : CC.SourceCore, ‖piece.tgt t - R s‖ < ε := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC P piece R
  have htest :=
    OriginalPureTwoFormTargetsPassEveryFlatCoreTest.pure_two_form_targets_pass_every_flat_core_test
      x d n S hS hAb pos anchor hn w hR hphi mu h3
  k036_bind (approximate_pure_target CC P) from_slots [htest]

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
    let R : CC.SourceCore →ₗ[ℝ] piece.Y := (targetInsertionLinear CC 0).comp P
    ∀ t : CC.TargetCore, t.1 = 0 →
      piece.tgt t ∈ closure (Set.range R) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s : CC.SourceCore, ‖piece.tgt t - R s‖ < ε := pure_two_form_targets_lie_in_the_flat_core_closure.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPureTwoFormTargetsLieInTheFlatCoreClosure
