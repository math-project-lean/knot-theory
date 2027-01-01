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
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoreOrthogonalityForcesAConstantScalar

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPureTwoFormTargetsPassEveryFlatCoreTest

universe u

private theorem scalar_against_pure_two (D : OriginalNativeAnalyticChannel.{0,u})
    (t : D.TargetCore) (ht : t.1 = 0)
    (f : ActualNativeCores.Scalar D.atlas D.colour D.adjoint (D.ordered 0)) :
    inner ℝ (targetInsertionLinear D 0 (zeroTwo D f)) (targetInsertionLinear D 0 t) = 0 := by
  rw [real_inner_comm, Knot036.Coh.target_perp D t f, ht, map_zero, map_zero, inner_zero_left]

private theorem test_pure_target (D : OriginalNativeAnalyticChannel.{0,u})
    (T : D.SourceCore →ₗ[ℝ] D.TargetCore)
    (K : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      ActualNativeCores.Scalar D.atlas D.colour D.adjoint (D.ordered 0)) :
    let G := Knot036.NativeGraph.graphPiece D T
    (∀ v : G.Y, (∀ s, inner ℝ v (G.tgt (T s)) = 0) →
      ∃ c, G.tgt (zeroTwo D (K c)) = v) →
    ∀ t : D.TargetCore, t.1 = 0 →
      ∀ v : G.Y, (∀ s, inner ℝ v (G.tgt (T s)) = 0) → inner ℝ v (G.tgt t) = 0 := by
  intro G classify t ht v hv
  obtain ⟨c, hc⟩ := classify v hv
  rw [← hc]
  exact scalar_against_pure_two D t ht (K c)

theorem pure_two_form_targets_pass_every_flat_core_test :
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
    let R := (targetInsertionLinear CC 0).comp P
    ∀ t : CC.TargetCore, t.1 = 0 →
      ∀ v : piece.Y, (∀ s : CC.SourceCore, inner ℝ v (R s) = 0) →
        inner ℝ v (piece.tgt t) = 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC P piece R
  have hscalar :=
    OriginalFlatCoreOrthogonalityForcesAConstantScalar.flat_core_orthogonality_forces_a_constant_scalar
      x d n S hS hAb pos anchor hn w hR hphi mu h3
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let _ : T2Space (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_t2Space x d S.completion
  let _ : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_compactSpace x d S.completion
  let B := (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28.native
  let R₀ := (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
  let K := fixedScalar B R₀ w.Q.D7.laws
  k036_bind (test_pure_target CC P) from_slots [K, hscalar]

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
    let R := (targetInsertionLinear CC 0).comp P
    ∀ t : CC.TargetCore, t.1 = 0 →
      ∀ v : piece.Y, (∀ s : CC.SourceCore, inner ℝ v (R s) = 0) →
        inner ℝ v (piece.tgt t) = 0 := pure_two_form_targets_pass_every_flat_core_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPureTwoFormTargetsPassEveryFlatCoreTest
