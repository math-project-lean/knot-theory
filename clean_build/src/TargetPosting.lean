import ChartSmoothCompactInverse
import GeometryTargetInverseSelfDual
import SelfDualPacket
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

set_option linter.unusedSectionVars false

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set
open Filter
open Topology
open MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02
open Geometry.GG26CanonicalFibre
open GG28Construction
open P036OriginalTargetDensity
open P037SameWitness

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
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "inv" => P038Geometry.originalPhysicalTargetInverse x d n S hS hAb pos anchor hn w.Q hR


theorem target_post (i : (A).Chart) (K : Set E4) (hc : IsCompact K) (hu : K ⊆ (A).domain i)
    (hG : ∀ g, (A).deck i g '' K = K) (v : E4 → EuclideanSpace ℝ (Fin 12))
    (hv : ContDiff ℝ ∞ v) (hs : ∀ z ∉ K, v z = 0) :
    ∃ s : (CC).TargetCore,
      (∀ z : E4, (s.1.val i z Fin.elim0, s.2.val.val i z) =
        (P038NativePacket.average (A) (fun j => NativeOrdered 4 0 ((F) j))
          (R₀).toNativeLinearTransport i
          (fun y => (continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm (((inv) i y (v y)).1))
          z Fin.elim0,
        P038NativePacket.average (A) (fun j => NativeAlternating 4 2 ((F) j))
          (R₂).toNativeLinearTransport i (fun y => ((inv) i y (v y)).2) z)) ∧
      ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
        (s.1.val j z Fin.elim0, s.2.val.val j z) = 0 := by
  let f := fun z : E4 => (inv) i z (v z)
  have hInverse := P038Geometry.originalPhysicalTargetInverse_smooth
    x d n S hS hAb pos anchor hn w.Q hR i
  have hh := Knot036.Chart.compact_inverse_smooth ((A).domain_open i) hc hu hv hs hInverse
  have hZero := hh.2
  have hSmooth := hh.1
  let L := (continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm
  let f₀ := fun z : E4 => L (f z).1
  let f₂ := fun z : E4 => (f z).2
  have hSmooth₀ : ContDiff ℝ ∞ f₀ := L.contDiff.comp hSmooth.fst
  have hSmooth₂ : ContDiff ℝ ∞ f₂ := hSmooth.snd
  have hZero₀ (z : E4) (hz : z ∉ K) : f₀ z = 0 :=
    (congrArg (fun p : (F) i × NativeAlternating 4 2 ((F) i) => L p.1) (hZero z hz)).trans
      (L.map_zero)
  have hZero₂ (z : E4) (hz : z ∉ K) : f₂ z = 0 :=
    congrArg Prod.snd (hZero z hz)
  have hSD (z : E4) (hz : z ∈ (A).domain i) : (H).star i z (f₂ z) = f₂ z :=
    P038Geometry.originalPhysicalTargetInverse_selfDual x d n S hS hAb pos anchor hn w.Q hR i z hz (v z)
  let p₀ := P038NativePacketOriginalStage.originalAveragedOrderedPacket
    x d n S hS hAb pos anchor hn w.Q hR 0 i K hc hu hG f₀ hSmooth₀ hZero₀
  have packetExists0 := average_self_dual
    x d n S hS hAb pos anchor hn w.Q hR i K hc hu hG f₂ hSmooth₂ hZero₂ hSD
  let p₂ := packetExists0.choose
  have hp₂ := packetExists0.choose_spec
  let p : P038NativePacketOriginalTargetStage.TargetPackets x d n S hS hAb pos anchor hn w.Q hR i K :=
    (p₀, p₂)
  let q := P038NativePacketOriginalTargetStage.originalTargetPacketSynthesis
    x d n S hS hAb pos anchor hn w.Q hR i K hc hu p
  let s : (CC).TargetCore := q.val
  refine ⟨s, ?_, ?_⟩
  · intro z
    have hRead := P038NativePacketOriginalTargetStage.originalTargetPacketSynthesis_readback
      x d n S hS hAb pos anchor hn w.Q hR i K hc hu p z
    let atZero := fun a : NativeOrdered 4 0 ((F) i) × NativeAlternating 4 2 ((F) i) =>
      (a.1 Fin.elim0, a.2)
    have h₂ := congrFun hp₂ z
    have hPair := congrArg
      (fun a : NativeAlternating 4 2 ((F) i) => (p₀.val z Fin.elim0, a)) h₂
    k036_done (congrArg atZero hRead).trans hPair
  · intro j z hz hOff
    let q₀ := P038NativePacketOriginalStage.originalOrderedPacketSynthesis
      x d n S hS hAb pos anchor hn w.Q hR 0 i K hc hu p₀
    have h₀ : s.1.val j z = 0 := by
      k036_done q₀.property.2 j z hz hOff
    have h₂ : s.2.val.val j z = 0 := by
      k036_done P038NativePacketOriginalTarget.originalSelfDualPacketSynthesis_support
        x d n S hS hAb pos anchor hn w.Q hR i K hc hu p₂ j z hz hOff
    have hSlot := congrArg (fun b : NativeOrdered 4 0 ((F) j) => b Fin.elim0) h₀
    k036_done congrArg₂ Prod.mk hSlot h₂

#print axioms target_post

end Knot036.Chart
end
