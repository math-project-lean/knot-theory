import ChartProductDet036
import ZeroPatch036
import ScaledDerivative036
import NeutralPost036
import P040SigmaTE12Call
import P032TE05SurfaceReadback
import P032TE05CupReadback
import P032TE08CupBasisReceiver
import P032TE06OriginalPositiveProduct
import PairSign036
import SplittingColumns036
import NeutralSpace036
import P040NE02SignedCount
import NativeGradient
import RadialPositive
import RadialMetric
import ZeroTags036
import CapGMatch
import PartialZero
import EndZone
import ReverseMatched
import SelectedOutput
import SectionCoordinates036
import ChartCoefficient036
import OutgoingPosting
import FullEndStar
import NativePack
import ReadOperator
import IncomingPosting
import RegularDetection
import RegularEndExtension
import ZeroEnergy
import DualOnCover
import CylinderHodgeInverse
import PhysicalTrace
import OrdinaryFirst
import CylinderRanks
import AddedFirst
import CenterDerivative036
import CapCoefficients
import AllRanks
import PhysicalQuadrant
import PhysicalCapEnergy
import FixedInverse036
import EndRawFirst
import AddedStar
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

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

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

local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "rowsAt" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR


def flat_srcRows (i : w.Q.D7.native.Chart) (s : (CC).SourceCore) (z : E4) :
    EuclideanSpace ℝ (Fin 12) :=
  (rowsAt) i z (s.val i z)


theorem flat_src_norm (i : w.Q.D7.native.Chart) (s : (CC).SourceCore) (z : E4)
    (hz : z ∈ w.Q.D7.native.domain i) :
    ‖flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu i s z‖ ^ 2 =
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


theorem flat_src_smooth (i : w.Q.D7.native.Chart) (s : (CC).SourceCore) :
    ContDiffOn ℝ ∞ (flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu i s)
      (w.Q.D7.native.domain i) := by
  have hRows := P038Geometry.originalPhysicalSource_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have hCore := NativeCompactCore.core_smooth s i
  k036_done hRows.clm_apply hCore


theorem flat_src_sum (i : w.Q.D7.native.Chart) (s t : (CC).SourceCore) (c : ℝ) (z : E4) :
    flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu i (s + c • t) z =
      flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu i s z +
        c • flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu i t z := by
  let L := (rowsAt) i z
  have hAdd := L.map_add (s.val i z) (c • t.val i z)
  have hSmul := L.map_smul c (t.val i z)
  k036_done hAdd.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 12) => L (s.val i z) + v) hSmul)

#print axioms flat_srcRows
#print axioms flat_src_norm
#print axioms flat_src_smooth
#print axioms flat_src_sum
end Knot036.Clear
