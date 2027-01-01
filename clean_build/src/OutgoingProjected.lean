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
local notation "δ" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta) true


local notation "Col" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

local notation "Q" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 (δ) (-(δ))
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "J" => P043OutgoingCylinderAtlas.ChartIndex x d n hn
local notation "active" => P043OriginalOutgoingCylinderTensor.active x d n
local notation "U" => P043GlobalOutgoingRegularEnergy.domain x d n hn
local notation "raw" => P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn


open Knot036.Back.Outgoing
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S
local notation "L" => P043GlobalOutgoingRegularFrame.frame x d n S hS hAb anchor 
local notation "rawRead" => P043GlobalOutgoingRegularEnergy.raw_read x d n S hS hAb anchor hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "w₀" => originalBaseWeight S hphi
local notation "op" => operatorCore S hS R0 R1 R2 Ra (w₀)
local notation "ord" => NativeTargetJets.alternatingCoreToOrdered Ra R2
local notation "W" => weightedInput S R1 (w₀)
local notation "α" => Analytic.A07.targetCore S hS R0 Ra
local notation "Γ" => P026LC.nativeLC A g
local notation "Z" => (0 : E4 → E4 →L[ℝ] (Col) →L[ℝ] (Col))

include pos in
theorem endpoint_projection (a : OriginalCore S 1 R1)
    (j : J) (z₀ : E4) (hp₀ : (oldC j.1).symm z₀ ∈ active)
    (z : E4) (hz : z ∈ (newC j).target) (hReg : z ∈ U j.1 z₀ hp₀) :
    let t : α := runLinear (op) a
    let b := raw j.1 z₀ hp₀ R1 (W a)
    let R := P043NativeTensorAlgebra.jet (Γ j.1) (Z) b 1 z
    let B := project (Q).metric (Q).hodge j z (((w₀).val (P (oldC j.1) z₀ hp₀ z).val)⁻¹ • R)
    B.1 = raw j.1 z₀ hp₀ R0 t.1 z Fin.elim0 ∧
      ∀ v, B.2 v = raw j.1 z₀ hp₀ R2 (ord t.2.val) z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let t : α := runLinear (op) a
  let b := raw j.1 z₀ hp₀ R1 (W a)
  let R := P043NativeTensorAlgebra.jet (Γ j.1) (Z) b 1 z
  let P₀ := P (oldC j.1) z₀ hp₀
  let q := P₀ z
  let f := L (oldC j.1) z₀ hp₀ z
  let T := mfderiv (𝓡 4) (𝓡 4) P₀ z
  let E := (P026Ordinary.actualOriginalFrame S.bundle q).symm.trans f.symm
  have hg := P043GlobalOutgoingRegularMetric.metric x d n S hS hn anchor w.B j.1 z₀ hp₀ z hReg.1 hReg.2
  have hs : StarRead S (Q).hodge j z q T E := by
    intro A₀ β hβ v
    have hr := regular_hodge x d n S hS hAb anchor hn w.B j.1 z₀ hp₀ z hReg A₀ β hβ v
    have hcal := P039CalibratedHodge.starOperator_actual P037BandFields.nativeBasis (Col)
      ((g).tensor j.1 z) β
    k036_done (congrArg (fun a : NativeAlternating 4 2 (Col) => a v) hcal).trans hr
  have hr := regular_first x d n S hS hAb pos anchor hn w.B
    j.1 z₀ hp₀ R1 (W a) z hReg
  have ha := rawRead j.1 z₀ hp₀ R0 t.1 z
  have hb := rawRead j.1 z₀ hp₀ R2 (ord t.2.val) z
  have hz' : z ∈ (Q).atlas.domain j := hz
  k036_bind (raw_project S hS R0 R1 R2 Ra (w₀) a (Q).metric (Q).hodge)
    from_slots [j,z,q,T,f,hz',Equiv.refl (Fin 4),hg,hs,R,
      raw j.1 z₀ hp₀ R0 t.1 z,raw j.1 z₀ hp₀ R2 (ord t.2.val) z,hr,ha,hb]

#print axioms endpoint_projection
end Outgoing
end Knot036.Atlas
end
