import VerticalPart036
import FullGreen036
import ScalarCohomology036
import SilentPhysicalNatural036
import ReadTangent036
import ChartOrtho036
import CokerTesting036
import OriginalCycles036
import SurfacePoint036
import FlatActualModelRow036
import SilentSourceParallel036
import SourceClosed036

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

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatSourceColourFormAndExteriorDerivative

universe u

theorem flat_source_colour_form_and_exterior_derivative :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (s : CC.SourceCore) (b : RGB), ∃ a : InvariantForm CC.atlas 1,
      (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model) (v : Fin 1 → CC.atlas.Model),
        a.coefficient i z v =
          (↑(inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
            (s.val i z v))) : ℂ)) ∧
      (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
        ∀ u v : CC.atlas.Model, (derivForm a).coefficient i z ![u,v] =
          (↑(inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
            ((realAlternationLinear 4 2 (CC.colour i)
              (orderedCovariantTensor CC.connection i (s.val i) z)) ![u,v]))) : ℂ)) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC s b
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let _ : T2Space (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_t2Space x d S.completion
  let B := (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28.native
  let R := (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 1
  refine ⟨oneForm B R s b, ?_, ?_⟩
  · intro i z v
    k036_done oneForm_apply B R s b i z v
  · intro i z hz u v
    k036_done visible_one x d n S hS hAb pos anchor hn w hR s b i z hz u v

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
    ∀ (s : CC.SourceCore) (b : RGB), ∃ a : InvariantForm CC.atlas 1,
      (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model) (v : Fin 1 → CC.atlas.Model),
        a.coefficient i z v =
          (↑(inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
            (s.val i z v))) : ℂ)) ∧
      (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
        ∀ u v : CC.atlas.Model, (derivForm a).coefficient i z ![u,v] =
          (↑(inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
            ((realAlternationLinear 4 2 (CC.colour i)
              (orderedCovariantTensor CC.connection i (s.val i) z)) ![u,v]))) : ℂ)) := flat_source_colour_form_and_exterior_derivative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFlatSourceColourFormAndExteriorDerivative
