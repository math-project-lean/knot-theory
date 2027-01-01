import RecoverAlternating
import PartialZero
import RegularDetection
import CylinderHodgeInverse
import CylinderRanks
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

namespace Incoming
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
variable (γ δ : ℝ)

local notation "I₀" => SphereTimeModel
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts

open P043OriginalIncomingInverseGeometry
variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
local notation "Vt" => Model 3 × ℝ
local notation "dep" => deep
local notation "ap" => activePoint
local notation "pp" => posting n x d S
local notation "Dd" => derivative n x d S hS hn
local notation "frm" => fun (p : dep) => P043OriginalIncomingPhysicalFibre.fibre x d n S hS hAb anchor hR tau ((ap) p)
local notation "go" => gIncoming x d n S hn anchor G
local notation "ZZ" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor G D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor G D26
local notation "cvZ" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "unwind" => P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn G
local notation "TT" => tangent x d S hS hAb anchor (I₀) (oldC) (cvZ)
local notation "mapP" => P043OriginalIncomingCylinderTensor.point x d n S

include pos in
theorem posted_value {q : ℕ} (s : (ZZ) q) (p : dep) (v : Fin q → Model 4) :
    (unwind) ((oldZ) s) ((pp) p) v =
      (go) p.val • ((frm) p).symm ((TT) ((oldZ) s) p.val
        (fun a => ((Dd) p).symm (v a))) := by
  have hs := signed_old x d n hn S hS hAb anchor G D26 s
  k036_done P043OriginalIncomingInverseTensor.tensor_read x d n S hS hAb anchor hR tau hn G
     pos D26 ((oldZ) s) hs p v

include pos in
theorem posted_cancel {q : ℕ} (s : (ZZ) q) (p : dep) (v : Fin q → Vt) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (frm) p ((unwind) ((oldZ) s) ((pp) p)
      (fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a))) =
      (go) p.val • (TT) ((oldZ) s) p.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let u : Fin q → Model 4 := fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a)
  have he : (fun a => ((Dd) p).symm (u a)) = v := by
    funext a
    exact (congrArg (fun z : Model 4 => ((Dd) p).symm z)
      (derivative_read n x d S hS hn p (v a)).symm).trans
      (((Dd) p).symm_apply_apply (v a))
  have h := posted_value x d n hn S hS hAb anchor G D26 pos hR tau s p u
  rw [he] at h
  refine (congrArg ((frm) p) h).trans ?_
  rw [map_smul,LinearIsometryEquiv.apply_symm_apply]

#print axioms posted_value
#print axioms posted_cancel

end Incoming
namespace Outgoing
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
variable (γ δ : ℝ)

local notation "I₀" => OutgoingNativeProductModel
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn

open P043OriginalOutgoingInverseGeometry
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "Vt" => BoundaryCoord × ℝ
local notation "dep" => deep x d n
local notation "ap" => activePoint x d n
local notation "pp" => posting x d n S
local notation "Dd" => derivative x d n hn S hS anchor G
local notation "frm" => fun (p : dep) => (P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor ((ap) p)).symm
local notation "go" => gOutgoing x d n S hn anchor G
local notation "ZZ" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor G D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor G D26
local notation "cvZ" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "unwind" => P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn G
local notation "TT" => tangent x d S hS hAb anchor (I₀) (oldC) (cvZ)
local notation "mapP" => P043OriginalOutgoingCylinderTensor.point x d n S

include pos in
theorem posted_value {q : ℕ} (s : (ZZ) q) (p : dep) (v : Fin q → Model 4) :
    (unwind) ((oldZ) s) ((pp) p) v =
      (go) p.val • ((frm) p).symm ((TT) ((oldZ) s) p.val
        (fun a => ((Dd) p).symm (v a))) := by
  have hs := signed_old x d n hn S hS hAb anchor G D26 s
  k036_done P043OriginalOutgoingInverseTensor.tensor_frame_read x d n S hS hAb anchor hn G
     pos D26 ((oldZ) s) hs p v

include pos in
theorem posted_cancel {q : ℕ} (s : (ZZ) q) (p : dep) (v : Fin q → Vt) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (frm) p ((unwind) ((oldZ) s) ((pp) p)
      (fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a))) =
      (go) p.val • (TT) ((oldZ) s) p.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let u : Fin q → Model 4 := fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a)
  have he : (fun a => ((Dd) p).symm (u a)) = v := by
    funext a
    exact (congrArg (fun z : Model 4 => ((Dd) p).symm z)
      (derivative_read x d n hn S hS anchor G p (v a)).symm).trans
      (((Dd) p).symm_apply_apply (v a))
  have h := posted_value x d n hn S hS hAb anchor G D26 pos s p u
  rw [he] at h
  refine (congrArg ((frm) p) h).trans ?_
  rw [map_smul,LinearIsometryEquiv.apply_symm_apply]

#print axioms posted_value
#print axioms posted_cancel

end Outgoing
end Knot036.Atlas
end
