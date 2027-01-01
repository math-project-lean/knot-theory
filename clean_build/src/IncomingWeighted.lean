import EndRawFirst
import EndActiveWeight
import NeckPieces
import EndHodgeRead
import PhysicalSlots
import CapVanishing
import PostedDualRead
import CutBySlots
import RawProjection
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 13000
set_option maxHeartbeats 4750000
set_option synthInstance.maxHeartbeats 380000
set_option linter.unusedSectionVars false

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037SameWitness P036OriginalTargetDensity
open P043NativeChannelCores P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (pos : PositiveNormalConvention S)
  (w : Paired x d n S hn anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
open KnotHolonomy.P043OriginalWeight KnotHolonomy.P036OriginalDifferentialPhysical
open KnotHolonomy.P036OriginalDifferentialCore P043RotationPhysicalCutoff
open Knot036.Cutoff
local notation "δ" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta) false


local notation "Col" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

namespace Incoming

variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)

local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 (δ) (-(δ))
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "newC" => P043IncomingCylinderAtlas.charts n
local notation "J" => P043IncomingCylinderAtlas.ChartIndex
local notation "active" => P043OriginalIncomingCylinderTensor.active
local notation "U" => P043GlobalIncomingRegularEnergy.domain
local notation "raw" => P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau
local notation "cutoff" => P043RotationPhysicalCutoff.gCylinder x d n S hn anchor w.B false


open Knot036.Back.Incoming
local notation "P" => P043OriginalIncomingCylinderRegular.physicalPoint x d n S
local notation "L" => P043GlobalIncomingRegularFrame.frame x d n S hS hAb anchor hR tau
local notation "rawRead" => P043GlobalIncomingRegularEnergy.raw_read x d n S hS hAb anchor hR tau
local notation "w₀" => originalBaseWeight S hphi
local notation "W" => weightedInput S R1 (w₀)

theorem endpoint_scaled (a : OriginalCore S 1 R1) (j : J) (z₀ : E4)
    (hp₀ : (oldC j.1).symm z₀ ∈ active) (z : E4) :
    raw j.1 z₀ hp₀ R1 (W a) z =
      (w₀).val (P (oldC j.1) z₀ hp₀ z).val • raw j.1 z₀ hp₀ R1 a z := by
  let ψ := P (oldC j.1) z₀ hp₀
  let f := L (oldC j.1) z₀ hp₀ z
  have h₁ := rawRead j.1 z₀ hp₀ R1 a z
  have h₂ := rawRead j.1 z₀ hp₀ R1 (W a) z
  k036_bind (raw_weight S R1 (w₀) a (V:=Col)) from_slots [ψ,z,f,raw j.1 z₀ hp₀ R1 a z,
    raw j.1 z₀ hp₀ R1 (W a) z,h₁,h₂]

theorem endpoint_active_weight (j : J) (z₀ : E4)
    (hp₀ : (oldC j.1).symm z₀ ∈ active) (z : E4)
    (hz : z ∈ U j.1 z₀ hp₀) (hc : cutoff ((Q).atlas.projection j z) ≠ 0) :
    (Q).weight.val ((Q).atlas.projection j z) = (w₀).val (P (oldC j.1) z₀ hp₀ z).val := by
  let p := (oldC j.1).symm z
  have hg : gIncoming x d n S hn anchor w.B p ≠ 0 := by
    intro h
    have hw := incoming_g_physical x d n S hn anchor w.B p
    apply hc
    k036_done hw.symm.trans h
  k036_done regular_weight x d n hn S hS hAb anchor w D26 hphi j.1 z₀ hp₀ z hz hg

theorem endpoint_smooth (j : J) (z : E4) (hz : z ∈ (newC j).target) :
    DifferentiableAt ℝ (fun y => cutoff ((Q).atlas.projection j y)) z := by
  let F := (newC j).symm
  have hf := ((incoming_g_smooth x d n S hn anchor w.B).comp_contMDiffOn F.contMDiffOn_toFun).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun y => cutoff (P043PhysicalCylinderProjection.Incoming.projection n (F y)))
      (newC j).target := hf.congr (fun y _ => (incoming_g_physical x d n S hn anchor w.B (F y)).symm)
  k036_done (hg.contDiffAt ((newC j).open_target.mem_nhds hz)).differentiableAt (by simp)

#print axioms endpoint_scaled
#print axioms endpoint_active_weight
#print axioms endpoint_smooth
end Incoming
end Knot036.Atlas
end
