import ZeroPatch036
import ChartProductDet036
import ScaledDerivative036
import NeutralPost036
import P032TE05SurfaceReadback
import P032TE05CupReadback
import P032TE08CupBasisReceiver
import P032TE06OriginalPositiveProduct
import NeutralSpace036
import K036OutgoingMixed
import NormalCover036
import RightCapRead
import PhysicalEnergyLaw
import PostedDerivative
import SelectedFull
import IncomingCentre
import CapSupport
import LeftCapRead
import PostedReturn
import EndHodgeRead
import ClosedSourceValues
import SubtypeRoots036
import InversePath036
import TestRegion036
import Unweight
import PullOne
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 12288

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Topology

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261114.NormalizedTarget058
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open GG28Construction P037SameWitness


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

local notation "CC" =>
  clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "B" => (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28.native
local notation "R" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR


def flat_tgtRows (i : w.Q.D7.native.Chart) (s : (CC).TargetCore) (z : E4) :
    EuclideanSpace ℝ (Fin 12) :=
  (R) i z (s.1.val i z Fin.elim0, s.2.val.val i z)

private theorem two_slots {Y : Type*} (a : Fin 2 → Y) : a = ![a 0, a 1] := by
  funext k
  fin_cases k <;> rfl

private theorem add_half (a b : ℝ) : a + b / 2 = a + (1 / 2 : ℝ) * b := by ring


theorem flat_tgt_norm (i : w.Q.D7.native.Chart) (s : (CC).TargetCore) (z : E4)
    (hz : z ∈ w.Q.D7.native.domain i) :
    ‖flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu i s z‖ ^ 2 =
      Analytic.W04.originalDensity x d n S anchor hn w.Q i z *
        P043ChannelMeasureTransport.targetEnergy (CC) 0 s (w.Q.D7.native.projection i z) := by
  let zz : ↑((A).domain i) := ⟨z, hz⟩
  let g := w.Q.D8.metric
  let e := Geometry.GG37.nativeMetricFrame (A) g i z
  let SD := Geometry.GG37.GenuineSDMetric (A) (F) (H) i z
    (Geometry.GG37.nativeMetricFrameCLE (A) g i z hz) (Geometry.GG37.nativeColour (A) (F) (B) i)
  let T : SD := ⟨s.2.val.val i z, by
    k036_done s.2.property i z hz⟩
  let p : NativeChartLocalization.genuineTargetFibre (H) g (B) i zz :=
    ⟨s.1.val i z Fin.elim0, T⟩
  have hPhys := P038Geometry.originalPhysicalTarget_norm_sq
    x d n S hS hAb pos anchor hn w.Q hR i zz p
  have hExterior : ‖p‖ ^ 2 = ‖s.1.val i z Fin.elim0‖ ^ 2 + ‖T‖ ^ 2 / 2 := by
    k036_done exterior_norm_sq ((F) i) SD p
  have hTwo : ‖T‖ ^ 2 =
      ∑ k : Fin 2 → Fin (A).dimension, ‖s.2.val.val i z (fun j => e (k j))‖ ^ 2 := by
    k036_done Geometry.GG37.actualGenuineMetric_norm_sq (A) (F) (H) g (B) i z hz T
  have hSlots : (∑ k : Fin 2 → Fin (A).dimension, ‖s.2.val.val i z (fun j => e (k j))‖ ^ 2) =
      ∑ k : Fin 2 → Fin (A).dimension, ‖s.2.val.val i z ![e (k 0), e (k 1)]‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun v : Fin 2 → E4 => ‖s.2.val.val i z v‖ ^ 2) (two_slots (fun j => e (k j)))
  have hEnergy := Knot036.Cutoff.target_zero_energy (CC) s i z hz
  have hFibre : ‖p‖ ^ 2 =
      P043ChannelMeasureTransport.targetEnergy (CC) 0 s (w.Q.D7.native.projection i z) := by
    let a := ‖s.1.val i z Fin.elim0‖ ^ 2
    let b := ∑ k : Fin 2 → Fin (A).dimension, ‖s.2.val.val i z ![e (k 0), e (k 1)]‖ ^ 2
    have heq : P043ChannelMeasureTransport.targetEnergy (CC) 0 s (w.Q.D7.native.projection i z) =
        a + (1 / 2 : ℝ) * b := by
      k036_done hEnergy
    exact hExterior.trans
      ((congrArg (fun v : ℝ => a + v / 2) (hTwo.trans hSlots)).trans ((add_half a b).trans heq.symm))
  k036_done hPhys.trans
    (congrArg (fun e₀ : ℝ => Analytic.W04.originalDensity x d n S anchor hn w.Q i z * e₀) hFibre)


theorem flat_tgt_smooth (i : w.Q.D7.native.Chart) (s : (CC).TargetCore) :
    ContDiffOn ℝ ∞ (flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu i s) (w.Q.D7.native.domain i) := by
  have hZero : ContDiffOn ℝ ∞ (fun z : E4 => s.1.val i z Fin.elim0) ((A).domain i) := by
    have h := (continuousMultilinearCurryFin0 ℝ E4 ((F) i)).contDiff.comp_contDiffOn
      (NativeCompactCore.core_smooth s.1 i)
    apply h.congr
    intro z _
    exact congrArg (fun v : Fin 0 → E4 => s.1.val i z v) (Subsingleton.elim _ 0)
  have hTwo : ContDiffOn ℝ ∞ (fun z : E4 => s.2.val.val i z) ((A).domain i) := by
    k036_done NativeCompactCore.core_smooth s.2.val i
  have hFrame := P038Geometry.originalPhysicalTarget_smooth x d n S hS hAb pos anchor hn w.Q hR i
  k036_done hFrame.clm_apply (hZero.prodMk hTwo)


theorem flat_tgt_sum (i : w.Q.D7.native.Chart) (s t : (CC).TargetCore) (c : ℝ) (z : E4) :
    flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu i (s + c • t) z =
      flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu i s z +
        c • flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu i t z := by
  let M : (CC).TargetCore →ₗ[ℝ] EuclideanSpace ℝ (Fin 12) :=
    ((R) i z).toLinearMap.comp (Knot036.Cutoff.observe (CC) i z)
  have h := (M.map_add s (c • t)).trans
    (congrArg (fun y : EuclideanSpace ℝ (Fin 12) => M s + y) (M.map_smul c t))
  k036_done h

#print axioms flat_tgtRows
#print axioms flat_tgt_norm
#print axioms flat_tgt_smooth
#print axioms flat_tgt_sum

end Knot036.Clear
end
