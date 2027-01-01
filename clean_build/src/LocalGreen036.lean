import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import GradientReading036
import TargetReading036
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import ChartDivergence036
import PeriodExact036
import PeriodSum036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import PairRepresentative036
import SegmentEdge036
import NativeDifferential036
import NativeStokes036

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
local notation "g" => w.Q.D8.metric

local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
local notation "rs" => flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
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
local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "ΓFr" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "InS" => (CC).sourceInsertion 0
local notation "InT" => (CC).targetInsertion 0
local notation "μ₀" i:arg => volume.restrict ((A).domain i)

local notation "Q₀" => zeroTwo (CC)
local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))
local notation "Fld" => asField (V:=(F))

private theorem local_move (a b : Plane → ℝ)
    (W : Set Plane) (A₀ B₀ : ℝ)
    (he : A₀ = (∫ z in W, a z) ∧ B₀ = (∫ z in W, b z))
    (hi : (∫ z in W, a z) = ∫ z in W, b z) : A₀ = B₀ :=
  he.1.trans (hi.trans he.2.symm)

theorem local_green (f : Sc) (s : One) (i : (A).Chart) (K : Set E4)
    (hk : IsCompact K) (hu : K ⊆ (A).domain i)
    (hs : ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
      s.val j z = 0)
    (ht : tsupport (s.val i) ⊆ K) :
    inner ℝ ((InS) ((Grad) f)) ((InS) s) =
      inner ℝ ((InT) ((Q₀) f)) ((InT) ((P) s)) := by
  let W : Set E4 := (A).domain i
  let a : Plane → ℝ := fun z => inner ℝ ((rs) i ((Grad) f) z) ((rs) i s z)
  let b : Plane → ℝ := fun z => inner ℝ ((rt) i ((Q₀) f) z) ((rt) i ((P) s) z)
  let ψ : E4 → (F) i := fun z => f.val i z Fin.elim0
  let α := (Fld) i (s.val i)
  have he := supported_integrals x d n S hS hAb pos anchor hn w hR hphi mu i K hk hu s
    ((Grad) f) ((Q₀) f) hs
  have hg := actual_frames x d n S anchor hn w i
  have hψ := scalar_smooth (V:=(F)) i (f.val i) (NativeCompactCore.core_smooth f i)
  have hα := line_smooth (V:=(F)) i (s.val i) (NativeCompactCore.core_smooth s i)
  have hts := (line_support (V:=(F)) i (s.val i)).trans ht
  have hk' : HasCompactSupport α := hk.of_isClosed_subset (isClosed_tsupport _) hts
  have ha := sr_integrable x d n S hS hAb pos anchor hn w hR hphi mu i ((Grad) f) s
  have hb := tg_integrable x d n S hS hAb pos anchor hn w hR hphi mu i ((Q₀) f) ((P) s)
  have hra := source_reading x d n S hS hAb pos anchor hn w hR hphi mu f s i
  have hrb (z : E4) (hz : z ∈ W) : b z =
      (HH) i z ^ 2 * inner ℝ (ψ z) (-∑ j,
        (fderiv ℝ α z ((RFr) i z (unit j)) ((RFr) i z (unit j)) -
          α z ((ΓFr) i z ((RFr) i z (unit j)) ((RFr) i z (unit j))))) := by
    have h1 := target_reading x d n S hS hAb pos anchor hn w hR hphi mu f s i z hz
    have h2 := minus_reading x d n S hS hAb pos anchor hn w hR hphi mu s i z hz
    k036_done h1.trans (congrArg (fun t => (HH) i z ^ 2 * inner ℝ (ψ z) t) h2)
  have hh : (∫ z in W, a z) = ∫ z in W, b z := by
    k036_bind (chart_divergence hg ψ α) from_slots [hψ,hα,hk',hts.trans hu,a,b,ha,hb,hra,hrb]
  k036_done local_move a b W _ _ he hh

#print axioms local_green
end Knot036.Coh
end
