import VerticalPart036
import TrivialKernel036
import FlatTwoForm036
import SignAt036
import RecoverSource036
import FullGreen036
import ScalarCohomology036
import RecoverTarget036
import OppositeExact036
import SilentPhysicalNatural036
import NaturalFrame036
import ClosedIntersection036
import ClearSheet036
import ReadTangent036
import AreaDomain036
import SilentSourceParallel036
import FlatActualModelRow036
import ClosedCriterion036
import ActualCoarse036
import AreaChange036
import ActualHeat
import ActualOrbit036
import OriginalTurns036
import ActualSheet036
import ChartCartan036
import SurfaceRows036
import AxisLC036
import AxialTransport036
import CoarseLinear036
import SurfacePoint036
import TangentPush036
import TangentAcross036
import NormalAcross036
import CoarseRegion036
import CenterRay036
import CanonicalAnchor036
import ScalarSplit036
import OriginalCycles036
import OriginalPositive036
import SourceClosed036
import SmoothNull036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 18000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff

namespace Knot036.Coh
open Knot036.Chart Knot036.Trivial Knot036.Clear

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing

local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => k036_call (Knot036.NativeGraph.plain (CC)) [(BL)]

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "piece" => k036_call (Knot036.NativeGraph.graphPiece (CC)) [(P)]
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion


open Knot036.Coh Knot036.Clear Knot036.Gaussian Knot036.Cutoff
open NativeTargetJets NativeExteriorJets I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28 P043ChannelMeasureTransport
open scoped RealInnerProductSpace
local notation "Bₐ" => (N).D28.native
local notation "InT" => (CC).targetInsertion 0
local notation "μ₀" i:arg => volume.restrict ((A).domain i)
local notation "Src" => (CC).SourceCore
local notation "Tgt" => (CC).TargetCore


local notation "Const" => fixedScalar (Bₐ) (R₀) w.Q.D7.laws
local notation "Perp" => k036_call (orthogonalTo (CC)) [(P)]
local notation "Emb" => (zeroTwo (CC)).comp (Const)

universe v

private theorem scalar_iff_channel (D : OriginalNativeAnalyticChannel.{u,v})
    (op : D.SourceCore →ₗ[ℝ] D.TargetCore)
    (f : RGB →ₗ[ℝ] ActualNativeCores.Scalar D.atlas D.colour D.adjoint (D.ordered 0))
    (h2 : ∀ t : D.TargetCore, orthogonalTo D op t → t.1 = 0 → t.2.val = 0)
    (t : D.TargetCore)
    (hs : orthogonalTo D op t → ∃ c, f c = t.1)
    (hv : orthogonalTo D op t → orthogonalTo D op (0,t.2))
    (ho : ∀ c, orthogonalTo D op (zeroTwo D (f c))) :
    orthogonalTo D op t ↔
      ∃ c, D.targetInsertion 0 (zeroTwo D (f c)) = D.targetInsertion 0 t := by
  constructor
  · intro ht
    have hc := hs ht
    have hz := h2 (0,t.2) (hv ht) rfl
    have he : zeroTwo D (f hc.choose) = t := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · exact hc.choose_spec
      · exact hz.symm
    exact ⟨hc.choose, congrArg (D.targetInsertion 0) he⟩
  · intro h s
    have he := congrArg (fun y => inner ℝ y (D.targetInsertion 0 (op s))) h.choose_spec
    exact he.symm.trans (ho h.choose s)

theorem scalar_iff
    (h2 : ∀ t : Tgt, (Perp) t → t.1 = 0 → t.2.val = 0)
    (t : Tgt) :
    (∀ s : Src, inner ℝ ((InT) t) ((InT) ((P) s)) = 0) ↔
      ∃ v, (InT) ((Emb) v) = (InT) t := by
  have hs := scalar_component x d n S hS hAb pos anchor hn w hR hphi mu t
  have hv := vertical_orthogonal x d n S hS hAb pos anchor hn w hR hphi mu t
  have ho := constant_ortho x d n S hS hAb pos anchor hn w hR hphi mu
  k036_bind (scalar_iff_channel (CC)) from_slots [(P),(Const),h2,t,hs,hv,ho]

theorem index_of_pure (h3 : 2 < n)
    (h2 : ∀ t : Tgt, (Perp) t → t.1 = 0 → t.2.val = 0) :
    (piece).D.index = -3 := by
  have hk := smooth_null x d n S hS hAb pos anchor hn w hR hphi mu h3
  have hi := constant_injective x d n S hS hAb pos anchor hn w hR hphi mu h3
  have ht := scalar_iff x d n S hS hAb pos anchor hn w hR hphi mu h2
  k036_bind (closed_neg_three x d n S hS hAb pos anchor hn w hR hphi mu)
    from_slots [hk,(Emb),hi,ht]

#print axioms scalar_iff_channel
#print axioms scalar_iff
#print axioms index_of_pure
end Knot036.Coh
end
