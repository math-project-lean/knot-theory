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
import ClosedSmooth036
import MinusThree036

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

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatCoreOrthogonalityForcesAConstantScalar

universe u

private theorem extend_core_test (D : OriginalNativeAnalyticChannel.{0,u})
    (T : D.SourceCore →ₗ[ℝ] D.TargetCore)
    (K : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      ActualNativeCores.Scalar D.atlas D.colour D.adjoint (D.ordered 0)) :
    let G := Knot036.NativeGraph.graphPiece D T
    (∀ v : G.Y, (∀ y, inner ℝ v (G.D y) = 0) → ∃ t, G.tgt t = v) →
    (∀ t : D.TargetCore, (∀ s, inner ℝ (G.tgt t) (G.tgt (T s)) = 0) ↔
      ∃ c, G.tgt (zeroTwo D (K c)) = G.tgt t) →
    ∀ v : G.Y, (∀ s, inner ℝ v (G.tgt (T s)) = 0) →
      ∃ c, G.tgt (zeroTwo D (K c)) = v := by
  intro G recover classify v hv
  have hD : (fun y => inner ℝ v (G.D y)) = fun _ => 0 := by
    apply G.source_dense.equalizer (continuous_const.inner G.D.continuous) continuous_const
    funext s
    exact hv s
  obtain ⟨t, ht⟩ := recover v (fun y => congrFun hD y)
  have hcore : ∀ s, inner ℝ (G.tgt t) (G.tgt (T s)) = 0 := by
    intro s
    rw [ht]
    exact hv s
  obtain ⟨c, hc⟩ := (classify t).mp hcore
  exact ⟨c, hc.trans ht⟩

theorem flat_core_orthogonality_forces_a_constant_scalar :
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
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : T2Space (ActualTwoCapAttachment x d S.completion) :=
      actualTwoCapAttachment_t2Space x d S.completion
    letI : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
      actualTwoCapAttachment_compactSpace x d S.completion
    let B := (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28.native
    let R₀ := (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
    ∀ v : piece.Y, (∀ s : CC.SourceCore, inner ℝ v (piece.tgt (P s)) = 0) →
      ∃ c, CC.targetInsertion 0 (zeroTwo CC (fixedScalar B R₀ w.Q.D7.laws c)) = v := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC P piece B R₀
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let _ : T2Space (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_t2Space x d S.completion
  let _ : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_compactSpace x d S.completion
  let K := fixedScalar B R₀ w.Q.D7.laws
  have hrec := Knot036.Clear.coker_core x d n S hS hAb pos anchor hn w hR hphi mu
  have hzero := Knot036.Coh.pure_zero x d n S hS hAb pos anchor hn w hR hphi mu h3
  have hiff := Knot036.Coh.scalar_iff x d n S hS hAb pos anchor hn w hR hphi mu hzero
  k036_bind (extend_core_test CC P) from_slots [K, hrec, hiff]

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
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : T2Space (ActualTwoCapAttachment x d S.completion) :=
      actualTwoCapAttachment_t2Space x d S.completion
    letI : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
      actualTwoCapAttachment_compactSpace x d S.completion
    let B := (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28.native
    let R₀ := (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
    ∀ v : piece.Y, (∀ s : CC.SourceCore, inner ℝ v (piece.tgt (P s)) = 0) →
      ∃ c, CC.targetInsertion 0 (zeroTwo CC (fixedScalar B R₀ w.Q.D7.laws c)) = v := flat_core_orthogonality_forces_a_constant_scalar.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFlatCoreOrthogonalityForcesAConstantScalar
