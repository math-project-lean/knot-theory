import TransferGraph
import TailEntry
import WeightedMass
import SevenErrors
import TwoEndTests
import MetricSymbol
import OriginalTargetTail
import WeightRead
import WeightChart
import CylinderTravelEscape
import PartialZero
import ReverseMatched
import SelectedOutput
import NativePack
import RegularDetection
import ZeroEnergy
import DualOnCover
import CylinderHodgeInverse
import CylinderRanks
import AllRanks
import PhysicalQuadrant

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10000

open Set MeasureTheory
open scoped ContDiff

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

local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "rowsAt" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR


def srcRows (i : w.Q.D7.native.Chart) (s : (CC).SourceCore) (z : E4) :
    EuclideanSpace ℝ (Fin 12) :=
  (rowsAt) i z (s.val i z)


theorem src_norm (i : w.Q.D7.native.Chart) (s : (CC).SourceCore) (z : E4)
    (hz : z ∈ w.Q.D7.native.domain i) :
    ‖srcRows x d n S hS hAb pos anchor hn w hR hphi mu i s z‖ ^ 2 =
      Analytic.W04.originalDensity x d n S anchor hn w.Q i z *
        P043ChannelMeasureTransport.sourceEnergy (CC) 0 s (w.Q.D7.native.projection i z) := by
  have hRows := P038Geometry.originalPhysicalSource_norm_sq x d n S hS hAb pos anchor hn w.Q hR
    i z hz (s.val i z)
  have hEnergy := Knot036.Cutoff.zero_order_energy (CC) 1 s i z hz
  have hSource := congrFun (P043GlobalOrderedChannelEnergy.source_read (CC) 0 s)
    ((CC).atlas.projection i z)
  have hCoefficient : NativeFiniteJets.orderedCoefficientEnergy
        (Geometry.GG37.nativeMetricFrame w.Q.D7.native w.Q.D8.metric i z) (s.val i z) =
      P043ChannelMeasureTransport.sourceEnergy (CC) 0 s (w.Q.D7.native.projection i z) := by
    k036_done hEnergy.symm.trans hSource
  have hScaled := congrArg (fun c : ℝ => Analytic.W04.originalDensity x d n S anchor hn w.Q i z * c)
    hCoefficient
  k036_done hRows.trans hScaled


theorem src_smooth (i : w.Q.D7.native.Chart) (s : (CC).SourceCore) :
    ContDiffOn ℝ ∞ (srcRows x d n S hS hAb pos anchor hn w hR hphi mu i s)
      (w.Q.D7.native.domain i) := by
  have hRows := P038Geometry.originalPhysicalSource_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have hCore := NativeCompactCore.core_smooth s i
  k036_done hRows.clm_apply hCore


theorem src_sum (i : w.Q.D7.native.Chart) (s t : (CC).SourceCore) (c : ℝ) (z : E4) :
    srcRows x d n S hS hAb pos anchor hn w hR hphi mu i (s + c • t) z =
      srcRows x d n S hS hAb pos anchor hn w hR hphi mu i s z +
        c • srcRows x d n S hS hAb pos anchor hn w hR hphi mu i t z := by
  let L := (rowsAt) i z
  have hAdd := L.map_add (s.val i z) (c • t.val i z)
  have hSmul := L.map_smul c (t.val i z)
  k036_done hAdd.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 12) => L (s.val i z) + v) hSmul)

#print axioms srcRows
#print axioms src_norm
#print axioms src_smooth
#print axioms src_sum
end Knot036.Chart
