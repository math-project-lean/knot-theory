import K036ExplicitApplication
import SliceGreen036
import TrivialKernel036
import ChartDivergence036
import RecoverSource036
import SmoothPrimitive036
import RecoverTarget036
import FlatDualColumn036
import ExteriorZero036
import FlatDeckIdentity036
import PhysicalNatural036
import ClosedIntersection036
import TangentRead036
import FoldSheet036
import ConeSlope036
import TwoCurlRows036
import ClearSheet036
import RowsIntegrable036
import LinearNeutral036
import FlatPrimalColumn036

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
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing

local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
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
local notation "InT" => (CC).targetInsertion 0
local notation "μ₀" i:arg => volume.restrict ((A).domain i)
local notation "Src" => (CC).SourceCore
local notation "Tgt" => (CC).TargetCore


theorem chart_ortho (t : Tgt)
    (h : ∀ s : Src, inner ℝ ((InT) t) ((InT) ((P) s)) = 0)
    (i : (A).Chart) (f : Plane → Fibre) (hf : TestIn ((A).domain i) f) :
    IntegrableOn (fun z => inner ℝ ((rt) i t z) ((L) i f z)) ((A).domain i) ∧
      (∫ z in (A).domain i, inner ℝ ((rt) i t z) ((L) i f z)) = 0 := by
  have coeff := k036_call (chart_coefficients x d n S hS hAb pos anchor hn w hR) [i]
  let a := Classical.choose coeff
  have zeroCoeff := Classical.choose_spec coeff
  let b := Classical.choose zeroCoeff
  have smooth := Classical.choose_spec zeroCoeff
  have ha := smooth.1
  have hb := smooth.2.1
  have hs := smooth.2.2
  let c := chartConnection x d n S hS hAb pos anchor hn w hR i
  let q := operate a (eraseColour a b c) f
  have hu := (A).domain_open i
  have hc := (connection_good x d n S hS hAb pos anchor hn w hR i).1
  have hq : TestIn ((A).domain i) q := hf.forward _ _ hu ha (erase_smooth ha hb hc)
  have he : EqOn ((L) i f) q ((A).domain i) := by
    intro z hz
    k036_bind (flat_chart_match x d n S hS hAb pos anchor hn w hR i a b)
      from_slots [hs,z,hz,f,(show ContDiffOn ℝ ∞ f ((A).domain i) from hf.1.contDiffOn)]
  have column := k036_call (flat_primal_column x d n S hS hAb pos anchor hn w hR hphi mu)
    [i, f, q, hf, hq, he]
  let s := Classical.choose column
  have ht := (Classical.choose_spec column).2
  have ortho := k036_call (h) [s]
  have hread : (bin q : Plane → Fibre) =ᵐ[μ₀ i] (L) i f :=
    hq.read.trans (ae_restrict_of_forall_mem hu.measurableSet he.symm)
  have hh := k036_call (flat_tgt_test x d n S hS hAb pos anchor hn w hR hphi mu)
    [i, t, bin q, (L) i f, hread]
  have paired := congrArg (inner ℝ ((InT) t)) ht.symm
  k036_done And.intro hh.1 (hh.2.symm.trans (paired.trans ortho))

#print axioms chart_ortho
end Knot036.Coh
end
