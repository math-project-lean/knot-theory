import K036ExplicitApplication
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
import ClosedIntersection036
import ClearSheet036
import ReadTangent036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import CanonicalAnchor036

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
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "tgt" => flat_tgtPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "piece" => Knot036.NativeGraph.graphPiece (CC) (P)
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
local notation "R₁" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 1
local notation "Sc" => (ActualNativeCores.Scalar (A) (F) (neutral (Bₐ)) (R₀))
local notation "Grad" => scalarGradient (Bₐ) (R₀) (R₁) w.Q.D7.laws
local notation "InS" => (CC).sourceInsertion 0
local notation "μ₀" i:arg => volume.restrict ((A).domain i)
local notation "Tgt" => (CC).TargetCore

local notation "Q₀" => zeroTwo (CC)

local notation "Const" => fixedScalar (Bₐ) (R₀) w.Q.D7.laws
local notation "Perp" => orthogonalTo (CC) (P)
local notation "Emb" => (zeroTwo (CC)).comp (Const)

theorem constant_ortho (c : RGB) : (Perp) ((Q₀) ((Const) c)) := by
  have hh := fixed_gradient (Bₐ) (R₀) (R₁) w.Q.D7.laws c
  have hg := green x d n S hS hAb pos anchor hn w hR hphi mu ((Const) c)
  k036_bind (zero_perp (CC) (P) ((Const) c) ((Grad) ((Const) c))) from_slots [hh,hg]

theorem scalar_component (t : Tgt) (ht : (Perp) t) :
    ∃ c, (Const) c = t.1 := by
  let f : Sc := t.1
  have hp := pure_grad x d n S hS hAb pos anchor hn w hR hphi mu f
  have he := green x d n S hS hAb pos anchor hn w hR hphi mu f ((Grad) f)
  have h0 : (InS) ((Grad) f) = 0 := by
    k036_bind (gradient_perp (CC) (P) t ((Grad) f)) from_slots [ht,hp,he]
  have hg := source_same x d n S hS hAb pos anchor hn w hR hphi mu ((Grad) f) 0
    (h0.trans (map_zero (sourceInsertionLinear (CC) 0)).symm)
  k036_done scalar_flat (Bₐ) (R₀) (R₁) w.Q.D7.laws (cap_preconnected x d n S) f hg

theorem vertical_orthogonal (t : Tgt) (ht : (Perp) t) :
    (Perp) (0,t.2) := by
  obtain ⟨c,hc⟩ := scalar_component x d n S hS hAb pos anchor hn w hR hphi mu t ht
  have hh := constant_ortho x d n S hS hAb pos anchor hn w hR hphi mu c
  have hq := Eq.mp (congrArg (fun f : Sc => (Perp) ((Q₀) f)) hc) hh
  k036_bind (subtract_scalar (CC) (P) t) from_slots [ht,hq]

theorem constant_injective (h3 : 2 < n) :
    Injective (((piece).tgt).comp (Emb)) := by
  intro a b hab
  have he := k036_call (target_same x d n S hS hAb pos anchor hn w hR hphi mu
    ((Q₀) ((Const) a)) ((Q₀) ((Const) b))) [hab]
  let i := (canonical_anchor x d n S anchor hn w h3).choose
  have hM : Nonempty (ActualTwoCapAttachment x d S.completion) :=
    ⟨(A).projection i 0⟩
  have hI := fixed_injective (Bₐ) (R₀) w.Q.D7.laws hM
  k036_done hI (congrArg Prod.fst he)

#print axioms constant_ortho
#print axioms scalar_component
#print axioms vertical_orthogonal
#print axioms constant_injective
end Knot036.Coh
end
