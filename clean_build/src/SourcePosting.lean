import ChartSmoothCompactInverse
import P037DeferredProofConversion
import FastBound
import KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P043OriginalProductCores
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalActualChannels
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037IncomingSourceOrientation
import P037OriginalCalibratedCopyData
import P037OutgoingSourceOrientation
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053E29OriginalLocalCore
import P053E29OriginalRestrictedCore
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre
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
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "inv" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR


theorem source_post (i : (A).Chart) (K : Set E4) (hc : IsCompact K) (hu : K ⊆ (A).domain i)
    (hG : ∀ g, (A).deck i g '' K = K) (v : E4 → EuclideanSpace ℝ (Fin 12))
    (hv : ContDiff ℝ ∞ v) (hs : ∀ z ∉ K, v z = 0) :
    ∃ s : (CC).SourceCore,
      s.val i = P038NativePacket.average (A) (fun j => NativeOrdered 4 1 ((CC).colour j))
        ((CC).ordered 1).toNativeLinearTransport i (fun z => (inv) i z (v z)) ∧
      ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K → s.val j z = 0 := by
  let f := fun z : E4 => (inv) i z (v z)
  have hInverse := P038Geometry.originalPhysicalSourceInverse_smooth
    x d n S hS hAb pos anchor hn w.Q hR i
  have hh := Knot036.Chart.compact_inverse_smooth ((A).domain_open i) hc hu hv hs hInverse
  have hZero := hh.2
  have hSmooth := hh.1
  let packet := P038NativePacketOriginalStage.originalAveragedOrderedPacket
    x d n S hS hAb pos anchor hn w.Q hR 1 i K hc hu hG f hSmooth hZero
  let stage := P038NativePacketOriginalStage.originalOrderedPacketSynthesis
    x d n S hS hAb pos anchor hn w.Q hR 1 i K hc hu packet
  have hr := P038NativePacketOriginalStage.originalOrderedPacketSynthesis_readback
    x d n S hS hAb pos anchor hn w.Q hR 1 i K hc hu packet
  refine ⟨stage.val, ?_, ?_⟩
  · p037_exact_deferred hr
  · p037_exact_deferred stage.property.2

#print axioms source_post
end Knot036.Chart
