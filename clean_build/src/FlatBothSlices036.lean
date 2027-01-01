import OutgoingMassRead
import RetainedMassRead
import AddedWeight
import EndActiveWeight
import OrdinaryRegion
import OutgoingWindow
import NeckPieces
import OutsideRule
import FlatClosedSourceValues036
import PhysicalSlots
import ClosedTargetValues
import ClosedSourceFrame
import SourceMatch
import FlatClosedTargetValues036
import OutputRoundtrip
import SelectedKeys
import OrdinaryReverse
import CylinderToNativeCap
import CapVanishing
import CapGapOutside
import JetGap
import GlobalTargetBack
import IncomingScatter
import OutgoingScatter
import PostedDualRead
import SlotSymbol
import CutBySlots
import RawProjection
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3100000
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

open P043NativeChannelCores P043ChannelMeasureTransport P039OriginalChannelDensity
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "A" => w.Q.D7.native

local notation "V" => (EuclideanSpace ℝ (Fin 12))
local notation "ν" j:arg => (volume.restrict ((A).domain j))

section
local notation "D" => sourceEnergy (CC) 0
local notation "v" => flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "u₀" => sourceInsertionLinear (CC) 0
local notation "Core" => (CC).SourceCore
local notation "H" => (CC).SourceSpace 0



theorem flat_source_slice (i : (A).Chart) :
    ∃ R : H →L[ℝ] Lp V 2 (ν i), ‖R‖ ≤ 1 ∧
      (∀ s : Core, (R ((CC).sourceInsertion 0 s) : E4 → V) =ᵐ[ν i] (v) i s) ∧
      (∀ (s : Core) (w' : Lp V 2 (ν i)), inner ℝ ((CC).sourceInsertion 0 s) (R.adjoint w') =
        ∫ z in (A).domain i, inner ℝ ((v) i s z) (w' z)) ∧
      ∀ s t : Core, (∀ j z, z ∈ (A).domain j →
        (A).projection j z ∉ (A).projection i '' (A).domain i → (v) j t z = 0) →
        inner ℝ ((CC).sourceInsertion 0 s) ((CC).sourceInsertion 0 t) =
          ∫ z in (A).domain i, inner ℝ ((v) i s z) ((v) i t z) := by
  have hd := sourceInsertion_denseRange (CC) 0
  have hl := flat_src_sum x d n S hS hAb pos anchor hn w hR hphi mu
  have hc := flat_src_smooth x d n S hS hAb pos anchor hn w hR hphi mu i
  have hnrm := flat_src_norm x d n S hS hAb pos anchor hn w hR hphi mu
  k036_bind (physical_slice x d n S anchor hn w.Q i (u₀) (v) (D)) from_slots
    [hd, hl, hc, sourceEnergy_integrable (CC) 0, source_norm_sq_integral (CC) 0, hnrm]

#print axioms flat_source_slice
end

section
local notation "D" => targetEnergy (CC) 0
local notation "v" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "u₀" => targetInsertionLinear (CC) 0
local notation "Core" => (CC).TargetCore
local notation "H" => (CC).TargetSpace 0



theorem flat_target_slice (i : (A).Chart) :
    ∃ R : H →L[ℝ] Lp V 2 (ν i), ‖R‖ ≤ 1 ∧
      (∀ s : Core, (R ((CC).targetInsertion 0 s) : E4 → V) =ᵐ[ν i] (v) i s) ∧
      (∀ (s : Core) (w' : Lp V 2 (ν i)), inner ℝ ((CC).targetInsertion 0 s) (R.adjoint w') =
        ∫ z in (A).domain i, inner ℝ ((v) i s z) (w' z)) ∧
      ∀ s t : Core, (∀ j z, z ∈ (A).domain j →
        (A).projection j z ∉ (A).projection i '' (A).domain i → (v) j t z = 0) →
        inner ℝ ((CC).targetInsertion 0 s) ((CC).targetInsertion 0 t) =
          ∫ z in (A).domain i, inner ℝ ((v) i s z) ((v) i t z) := by
  have hd := P043NativeChannelCores.targetInsertion_denseRange (CC) 0
  have hl := flat_tgt_sum x d n S hS hAb pos anchor hn w hR hphi mu
  have hc := flat_tgt_smooth x d n S hS hAb pos anchor hn w hR hphi mu i
  have hnrm := flat_tgt_norm x d n S hS hAb pos anchor hn w hR hphi mu
  k036_bind (physical_slice x d n S anchor hn w.Q i (u₀) (v) (D)) from_slots
    [hd, hl, hc, targetEnergy_integrable (CC) 0, target_norm_sq_integral (CC) 0, hnrm]

#print axioms flat_target_slice
end

end Knot036.Clear
end
