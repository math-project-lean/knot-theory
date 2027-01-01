import OriginalProjection
import PhysicalControls
import OutgoingProjected
import OutgoingWeighted
import NeckSurjective
import EndSlots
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
local notation "Hs" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 (δ) (-(δ))
local notation "Ht" => P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26 Ra R2 R0 (δ) (-(δ))
local notation "active" => P043OriginalOutgoingCylinderTensor.active x d n
local notation "U" => P043GlobalOutgoingRegularEnergy.domain x d n hn
local notation "raw" => P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn
local notation "cutoff" => P043RotationPhysicalCutoff.gCylinder x d n S hn anchor w.B true


open Knot036.Back.Outgoing
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S
local notation "rawSmooth" => P043GlobalOutgoingRegularEnergy.raw_smooth x d n S hS hAb pos anchor hn
local notation "Uopen" => P043GlobalOutgoingRegularEnergy.domain_open x d n hn
local notation "w₀" => originalBaseWeight S hphi
local notation "op" => operatorCore S hS R0 R1 R2 Ra (w₀)
local notation "ord" => NativeTargetJets.alternatingCoreToOrdered Ra R2
local notation "W" => weightedInput S R1 (w₀)
local notation "α" => Analytic.A07.targetCore S hS R0 Ra
local notation "EE" => P043OriginalEnergyReadback.energy S hS R1 0

theorem endpoint_symbol
    (BL : NativeAdjointLaws (Q).atlas (Q).atlasLaws (Q).colour (Q).adjoint)
    (a : OriginalCore S 1 R1)
    (j : J) (z₀ : E4) (hp₀ : (oldC j.1).symm z₀ ∈ active)
    (z : E4) (hz : z ∈ (newC j).target) (hReg : z ∈ U j.1 z₀ hp₀) :
    SymbolAt (Q) (nativeCore (Q) BL (runLinear (Hs) a) - runLinear (Ht) (runLinear (op) a))
      (cutoff) ((Q).atlas.projection j z) ((EE) a (P (oldC j.1) z₀ hp₀ z).val) := by
  let t : α := runLinear (op) a
  let r := runLinear (Hs) a
  let t' := runLinear (Ht) t
  let u := raw j.1 z₀ hp₀ R1 a
  let b := raw j.1 z₀ hp₀ R1 (W a)
  let c := fun y => (w₀).val (P (oldC j.1) z₀ hp₀ y).val
  let v₀ := raw j.1 z₀ hp₀ R0 t.1 z
  let v₂ := raw j.1 z₀ hp₀ R2 (ord t.2.val) z
  let k := fun y => cutoff ((Q).atlas.projection j y)
  have hpos : ∀ p, 0 ≤ (cutoff) p := fun p =>
    (cylinder_quadrant x d n S anchor hn w true p).2.1
  have hf := endpoint_smooth x d n hn S hS hAb anchor D26 w j z hz
  have hU := Uopen j.1 z₀ hp₀
  have hb : DifferentiableAt ℝ b z :=
    ((rawSmooth j.1 z₀ hp₀ R1 (W a)).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hReg)
  have hσ := regular_slots x d n hn S hS hAb anchor D26 pos w R1 R0 Ra R2 (δ) 
      a t j z₀ hp₀
  have h₀₂ := (hσ z hz hReg).2
  have h₁ : ∀ᶠ y in 𝓝 z, r.val j y = k y • u y := by
    filter_upwards [(newC j).open_target.mem_nhds hz,hU.mem_nhds hReg] with y hy h
    exact (hσ y hy h).1
  have hs : ∀ᶠ y in 𝓝 z, b y = c y • u y := by
    exact Filter.Eventually.of_forall
      (endpoint_scaled x d n hn S hS hAb anchor R1 hphi  a j z₀ hp₀)
  have hw : ∀ᶠ y in 𝓝 z, k y ≠ 0 → (Q).weight.val ((Q).atlas.projection j y) = c y := by
    filter_upwards [hU.mem_nhds hReg] with y hy
    exact endpoint_active_weight x d n hn S hS hAb anchor D26 w hphi j z₀ hp₀ y hy
  have hp := endpoint_projection x d n hn S hS hAb anchor D26 pos w
    R1 R0 Ra R2 hphi  a j z₀ hp₀ z hz hReg
  have hm := regular_value x d n S hS hAb pos anchor hn w.B
      j.1 z₀ hp₀ R1 a z hReg
  let mass := (EE) a (P (oldC j.1) z₀ hp₀ z).val
  k036_bind (cut_by_slots Q) from_slots [j,z,BL,hz,r,t',cutoff,hpos,hf,u,b,c,hb,
    h₁,hs,hw,v₀,v₂,h₀₂.1,h₀₂.2,hp,mass,hm]

#print axioms endpoint_symbol
end Outgoing
end Knot036.Atlas
end
