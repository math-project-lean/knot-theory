import NeckPieces
import PostedDualRead
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037ActualNative P037NativeAtlas P037ProductCalibration
open Geometry.GG41Original Geometry.GG41Product NativeCompactCore
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry

open Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u

open P053E29Cap
open SourceEndpointContracts
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped P053E29Cap
set_option synthInstance.maxHeartbeats 300000
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "Col" => InitialFibre x d S hS hAb anchor


open P036OriginalTargetDensity P043NativeChannelCores
open P037OrientedCharts
open P043RotationRestrictedCore SourceCapFilledHausdorff
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

open P053N12OriginalChannelDifferential
open scoped RealInnerProductSpace InnerProductSpace

open P037IncomingAuxiliary P037IncomingGeometry P039FlatSignedSource P043RotationNativeCoordinates
open SourceCapBranchedCarrier SourceCapFilledChartedSpace

open P037Hodge P037BandFields ASDAdjoint

open ASDGeometry ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff
open Knot036.Return
variable (pos : PositiveNormalConvention S)

open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037SameWitness KnotHolonomy.P036OriginalNativeHodgeData

namespace Incoming
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
variable (γ δ : ℝ)

local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "L" => P053N12OriginalCylinderGenuineCore.Incoming.sourceEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)

open P043OriginalIncomingInverseGeometry
variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)
local notation "dep" => deep
local notation "ap" => activePoint
local notation "pp" => posting n x d S
local notation "go" => gIncoming x d n S hn anchor G
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor G D26
local notation "cvZ" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "unwind" => P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn G
local notation "mop" => P043OriginalIncomingCylinderHodge.positivePull x d n S hS hAb anchor hR tau 

local notation "valT" => fun (s : (C).TargetCore) => (oldZ) ((TZ) s.2)
local notation "phys" => fun (s : (C).TargetCore) => (unwind) ((valT) s)

include pos in
theorem deep_sd (s : (C).TargetCore) (p : dep) :
    ∃ A : TangentSpace (𝓡 4) ((pp) p) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((pp) p),
      (phys) s ((pp) p) = A.toContinuousMultilinearMap ∧
      hodgeAt S.completion S.metricData.metric ((pp) p) A=A := by
  obtain ⟨A,hA⟩ := posted_alternating x d n hn S hS hAb anchor G D26 pos δ hR tau s p
  refine ⟨A,hA,?_⟩
  obtain ⟨i,hi⟩ := (cvZ) p.val
  let z := (oldC) i p.val
  have hz := ((oldC) i).map_source hi
  have hp : ((oldC) i).symm z = p.val := ((oldC) i).left_inv hi
  have ht : 1 < p.val.2 := p.property.2
  apply Knot036.Return.Incoming.positive_inverse x d n S hS hAb anchor hR tau hn ((ap) p) ht i z hz hp A
  obtain ⟨F₀,hf,hstar⟩ := old_selfdual x d n hn S hS hAb anchor G D26 δ s i z hz
  have hh := positive_return x d n hn S hS hAb anchor G D26 pos δ hR tau s p A hA i z hz hp
  have he : (mop) ((ap) p) i z A = (go) p.val • F₀ := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [hf] at hh
    exact congrArg (fun t:NativeOrdered 4 2 (Col) => t v) hh
  rw [he]
  exact P043CoreCapCylinderPositiveHodge.selfDual_smul _ _ _ hstar

include pos in
theorem return_sd (s : (C).TargetCore) (p : Complement S.completion) :
    ∃ A : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] Fiber S.bundle p,
      (phys) s p = A.toContinuousMultilinearMap ∧
      hodgeAt S.completion S.metricData.metric p A=A := by
  by_cases h : p ∈ range (pp)
  · obtain ⟨z,rfl⟩ := h
    exact deep_sd x d n hn S hS hAb anchor G D26 pos δ hR tau s z
  · exact zero_sd S.completion S.metricData.metric p ((phys) s p)
      (P043OriginalIncomingInverseTensor.tensor_outside x d n S hS hAb anchor hR tau hn G ((valT) s) p h)

#print axioms deep_sd
#print axioms return_sd

end Incoming
namespace Outgoing
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
variable (γ δ : ℝ)

local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "L" => P053N12OriginalCylinderGenuineCore.Outgoing.sourceEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)

open P043OriginalOutgoingInverseGeometry
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)
local notation "dep" => deep x d n
local notation "ap" => activePoint x d n
local notation "pp" => posting x d n S
local notation "go" => gOutgoing x d n S hn anchor G
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor G D26
local notation "cvZ" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "unwind" => P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn G
local notation "mop" => P043OriginalOutgoingCylinderHodge.positivePull x d n S hS hAb anchor hn 

local notation "valT" => fun (s : (C).TargetCore) => (oldZ) ((TZ) s.2)
local notation "phys" => fun (s : (C).TargetCore) => (unwind) ((valT) s)

include pos in
theorem deep_sd (s : (C).TargetCore) (p : dep) :
    ∃ A : TangentSpace (𝓡 4) ((pp) p) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((pp) p),
      (phys) s ((pp) p) = A.toContinuousMultilinearMap ∧
      hodgeAt S.completion S.metricData.metric ((pp) p) A=A := by
  obtain ⟨A,hA⟩ := posted_alternating x d n hn S hS hAb anchor G D26 pos δ s p
  refine ⟨A,hA,?_⟩
  obtain ⟨i,hi⟩ := (cvZ) p.val
  let z := (oldC) i p.val
  have hz := ((oldC) i).map_source hi
  have hp : ((oldC) i).symm z = p.val := ((oldC) i).left_inv hi
  have ht : 1 < p.val.2 := p.property.2
  apply Knot036.Return.Outgoing.positive_inverse x d n S hS hAb anchor hn G ((ap) p) ht i z hz hp A
  obtain ⟨F₀,hf,hstar⟩ := old_selfdual x d n hn S hS hAb anchor G D26 δ s i z hz
  have hh := positive_return x d n hn S hS hAb anchor G D26 pos δ s p A hA i z hz hp
  have he : (mop) ((ap) p) i z A = (go) p.val • F₀ := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [hf] at hh
    exact congrArg (fun t:NativeOrdered 4 2 (Col) => t v) hh
  rw [he]
  exact P043CoreCapCylinderPositiveHodge.selfDual_smul _ _ _ hstar

include pos in
theorem return_sd (s : (C).TargetCore) (p : Complement S.completion) :
    ∃ A : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] Fiber S.bundle p,
      (phys) s p = A.toContinuousMultilinearMap ∧
      hodgeAt S.completion S.metricData.metric p A=A := by
  by_cases h : p ∈ range (pp)
  · obtain ⟨z,rfl⟩ := h
    exact deep_sd x d n hn S hS hAb anchor G D26 pos δ s z
  · exact zero_sd S.completion S.metricData.metric p ((phys) s p)
      (P043OriginalOutgoingInverseTensor.tensor_outside x d n S hS hAb anchor hn G ((valT) s) p h)

#print axioms deep_sd
#print axioms return_sd

end Outgoing
end Knot036.Atlas
end
