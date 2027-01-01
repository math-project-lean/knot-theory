import K036OutgoingMixed
import CapSupport
import PostedReturn
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 2100000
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


open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037SameWitness KnotHolonomy.P036OriginalNativeHodgeData
variable (w : Paired x d n S hn anchor)

-- These aliases are the instances used to define the parent cylinder tensors.
local notation "V₀" => P037OriginalFlat.InitialFibre x d S hS hAb anchor
local instance atlasSquareNorm : NormedAddCommGroup V₀ :=
  P043InitialFibreInstances.normed x d S hS hAb anchor
local instance atlasSquareInner : InnerProductSpace ℝ V₀ :=
  P043InitialFibreInstances.inner x d S hS hAb anchor

private theorem finish_eq {X : Sort*} {a b : X} (h : a = b) (c : X)
    (k : b = c) : a = c := h.trans k

private theorem weighted_invert {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X ≃ₗᵢ[ℝ] Y) (c : ℝ) (b : Y) (a : X)
    (h : b = c • L a) : c • L.symm b = c ^ 2 • a := by
  rw [h,map_smul,LinearIsometryEquiv.symm_apply_apply,smul_smul,pow_two]

private theorem weighted_twice {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : ℝ) (b a : Y) (h : b = c • a) : c • b = c ^ 2 • a := by
  rw [h,smul_smul,pow_two]

namespace Incoming

local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn w.B .incomingCylinder j
local notation "Y" => IncomingCylinder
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
local notation "go" => gIncoming x d n S hn anchor w.B
local notation "ZZ" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26
local notation "cvZ" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "TT" => tangent x d S hS hAb anchor (I₀) (oldC) (cvZ)
local notation "mapP" => P043OriginalIncomingCylinderTensor.point x d n S


local notation "coreA" => P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w
local notation "knownA" => P043OriginalIncomingCylinderLocal.known x d n
local notation "rho" => toRetained x d n hn S hS hAb anchor D26 pos w hR tau 


variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) r)
local notation "tRead" => P043OriginalIncomingCylinderCore.core_tangent_read x d n S hS hAb anchor hR tau hn w
local notation "tensorℝ" => P043OriginalIncomingCylinderTensor.regularTensor x d n S hS hAb anchor hR tau 

include pos in
theorem forward_deep (s : OriginalCore S r R) (p : dep) (v : Fin r → Vt) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (TT) ((coreA) R s) p.val v =
      (go) p.val • (frm) p (physicalTensor S R s ((pp) p)
        (fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h₀ := (tRead) R s p.val (P043OriginalIncomingSourceRoundtrip.deep_known x d n p) v
  have h₁ := DFunLike.congr_fun
    (P043OriginalIncomingCylinderTensor.tensor_active x d n S hS hAb anchor hR tau R s hn w.B ((ap) p)) v
  have h₂ := P043OriginalIncomingCylinderTensor.regularTensor_apply x d n S hS hAb anchor hR tau R s ((ap) p) v
  let u : Fin r → Model 4 := fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a)
  have he : (tensorℝ) R s ((ap) p) v =
      (frm) p (physicalTensor S R s ((pp) p) u) := by
    have hf := P043OriginalIncomingPhysicalFibre.fibre_read x d n S hS hAb anchor hR tau
      ((ap) p) (physicalTensor S R s ((pp) p) u)
    p053_kernel_application (finish_eq h₂ ((frm) p (physicalTensor S R s ((pp) p) u))) [hf.symm]
  have hw := congrArg (fun m : V₀ => (go) p.val • m) he
  p053_kernel_application (finish_eq h₀ ((go) p.val • (frm) p (physicalTensor S R s ((pp) p) u)))
    [h₁.trans hw]

include pos in
theorem forward_small (s : OriginalCore S r R) (p : Y) (hp : p ∈ knownA)
    (ht : p.2 < 2) (v : Fin r → Vt) : (TT) ((coreA) R s) p v = 0 := by
  have hy : p.2 ≤ 2 + w.B.gamma / 3 := ht.le.trans (le_add_of_nonneg_right (div_nonneg w.B.gamma_pos.le (by norm_num)))
  have h₀ := (tRead) R s p hp v
  have h₁ := P043OriginalIncomingCylinderTensor.tensor_low x d n S hS hAb anchor hR tau R s hn w.B p hy
  p053_kernel_application (finish_eq h₀ 0) [DFunLike.congr_fun h₁ v]

theorem backward_outside (s : (ZZ) r) (p : Complement S.completion) (hp : p ∉ range (pp)) :
    physicalTensor S R ((rho) R s) p = 0 := by
  have hp₀ := congrFun (toRetained_physical x d n hn S hS hAb anchor D26 pos w hR tau R s) p
  p053_kernel_application (finish_eq hp₀ 0)
    [P043OriginalIncomingInverseTensor.tensor_outside x d n S hS hAb anchor hR tau hn w.B ((oldZ) s) p hp]

theorem backward_forward (s : OriginalCore S r R) (b : (ZZ) r)
    (hb : (oldZ) b = (coreA) R s) (p : dep) (v : Fin r → Model 4) :
    physicalTensor S R ((rho) R b) ((pp) p) v =
      (go) p.val ^ 2 • physicalTensor S R s ((pp) p) v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let u : Fin r → Vt := fun a => ((Dd) p).symm (v a)
  have he : (fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (u a)) = v := by
    funext a
    exact (derivative_read n x d S hS hn p (u a)).symm.trans (((Dd) p).apply_symm_apply (v a))
  have hs := forward_deep x d n hn S hS hAb anchor pos w hR tau R s p u

  have hder := congrArg (fun vs : Fin r → Model 4 =>
    (go) p.val • (frm) p (physicalTensor S R s ((pp) p) vs)) he
  have hold := congrArg (fun t => (TT) t p.val u) hb
  have ht : (TT) ((oldZ) b) p.val u =
      (go) p.val • (frm) p (physicalTensor S R s ((pp) p) v) := by
    p053_kernel_application (finish_eq hold ((go) p.val • (frm) p (physicalTensor S R s ((pp) p) v)))
      [hs.trans hder]
  have h := posted_value x d n hn S hS hAb anchor w.B D26 pos hR tau b p v
  have hmul := weighted_invert ((frm) p) ((go) p.val) _ _ ht
  have hp₀ := congrFun (toRetained_physical x d n hn S hS hAb anchor D26 pos w hR tau R b) ((pp) p)
  have hv := DFunLike.congr_fun hp₀ v
  p053_kernel_application (finish_eq hv ((go) p.val ^ 2 • physicalTensor S R s ((pp) p) v))
    [h.trans hmul]

theorem forward_backward (s : (ZZ) r) (p : dep) (v : Fin r → Vt) :
    (TT) ((coreA) R ((rho) R s)) p.val v =
      (go) p.val ^ 2 • (TT) ((oldZ) s) p.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hs := forward_deep x d n hn S hS hAb anchor pos w hR tau R ((rho) R s) p v
  let u : Fin r → Model 4 := fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a)
  have hp₀ := congrFun (toRetained_physical x d n hn S hS hAb anchor D26 pos w hR tau R s) ((pp) p)
  have hv := DFunLike.congr_fun hp₀ u
  have hw := congrArg (fun a => (go) p.val • (frm) p a) hv
  have h := posted_cancel x d n hn S hS hAb anchor w.B D26 pos hR tau s p v
  have hmul := weighted_twice ((go) p.val) _ _ h
  p053_kernel_application (finish_eq hs ((go) p.val ^ 2 • (TT) ((oldZ) s) p.val v))
    [hw.trans hmul]

#print axioms forward_deep
#print axioms forward_small
#print axioms backward_outside
#print axioms backward_forward
#print axioms forward_backward

end Incoming

namespace Outgoing

local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn w.B .outgoingCylinder j
local notation "Y" => OutgoingCylinder x d n
variable (γ δ : ℝ)

local notation "I₀" => OutgoingNativeProductModel
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn

open P043OriginalOutgoingInverseGeometry
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "Vt" => BoundaryCoord × ℝ
local notation "dep" => deep x d n
local notation "ap" => activePoint x d n
local notation "pp" => posting x d n S
local notation "Dd" => derivative x d n hn S hS anchor w.B
local notation "frm" => fun (p : dep) => (P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor ((ap) p)).symm
local notation "go" => gOutgoing x d n S hn anchor w.B
local notation "ZZ" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26
local notation "cvZ" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "TT" => tangent x d S hS hAb anchor (I₀) (oldC) (cvZ)
local notation "mapP" => P043OriginalOutgoingCylinderTensor.point x d n S


local notation "coreA" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w
local notation "knownA" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "rho" => toRetained x d n hn S hS hAb anchor D26 pos w 


variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) r)
local notation "tRead" => P043OriginalOutgoingCylinderCore.core_tangent_read x d n S hS hAb pos anchor hn w
local notation "tensorℝ" => P043OriginalOutgoingCylinderTensor.regularTensor x d n S hS hAb anchor 

include pos in
theorem forward_deep (s : OriginalCore S r R) (p : dep) (v : Fin r → Vt) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (TT) ((coreA) R s) p.val v =
      (go) p.val • (frm) p (physicalTensor S R s ((pp) p)
        (fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h₀ := (tRead) R s p.val (Or.inr p.property.1) v
  have h₁ := DFunLike.congr_fun
    (P043OriginalOutgoingCylinderTensor.tensor_active x d n S hS hAb anchor R s hn w.B ((ap) p)) v
  have h₂ := P043OriginalOutgoingCylinderTensor.regularTensor_apply x d n S hS hAb anchor R s ((ap) p) v
  let u : Fin r → Model 4 := fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a)
  have he : (tensorℝ) R s ((ap) p) v =
      (frm) p (physicalTensor S R s ((pp) p) u) := by
    p053_kernel_application (h₂) []
  have hw := congrArg (fun m : V₀ => (go) p.val • m) he
  p053_kernel_application (finish_eq h₀ ((go) p.val • (frm) p (physicalTensor S R s ((pp) p) u)))
    [h₁.trans hw]

include pos in
theorem forward_small (s : OriginalCore S r R) (p : Y) (hp : p ∈ knownA)
    (ht : p.2 < 2) (v : Fin r → Vt) : (TT) ((coreA) R s) p v = 0 := by
  have hy : p.2 ≤ 2 + w.B.gamma / 3 := ht.le.trans (le_add_of_nonneg_right (div_nonneg w.B.gamma_pos.le (by norm_num)))
  have h₀ := (tRead) R s p hp v
  have h₁ := P043OriginalOutgoingCylinderTensor.tensor_low x d n S hS hAb anchor R s hn w.B p hy
  p053_kernel_application (finish_eq h₀ 0) [DFunLike.congr_fun h₁ v]

theorem backward_outside (s : (ZZ) r) (p : Complement S.completion) (hp : p ∉ range (pp)) :
    physicalTensor S R ((rho) R s) p = 0 := by
  have hp₀ := congrFun (toRetained_physical x d n hn S hS hAb anchor D26 pos w R s) p
  p053_kernel_application (finish_eq hp₀ 0)
    [P043OriginalOutgoingInverseTensor.tensor_outside x d n S hS hAb anchor hn w.B ((oldZ) s) p hp]

theorem backward_forward (s : OriginalCore S r R) (b : (ZZ) r)
    (hb : (oldZ) b = (coreA) R s) (p : dep) (v : Fin r → Model 4) :
    physicalTensor S R ((rho) R b) ((pp) p) v =
      (go) p.val ^ 2 • physicalTensor S R s ((pp) p) v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let u : Fin r → Vt := fun a => ((Dd) p).symm (v a)
  have he : (fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (u a)) = v := by
    funext a
    exact (derivative_read x d n hn S hS anchor w.B p (u a)).symm.trans (((Dd) p).apply_symm_apply (v a))
  have hs := forward_deep x d n hn S hS hAb anchor pos w R s p u

  have hder := congrArg (fun vs : Fin r → Model 4 =>
    (go) p.val • (frm) p (physicalTensor S R s ((pp) p) vs)) he
  have hold := congrArg (fun t => (TT) t p.val u) hb
  have ht : (TT) ((oldZ) b) p.val u =
      (go) p.val • (frm) p (physicalTensor S R s ((pp) p) v) := by
    p053_kernel_application (finish_eq hold ((go) p.val • (frm) p (physicalTensor S R s ((pp) p) v)))
      [hs.trans hder]
  have h := posted_value x d n hn S hS hAb anchor w.B D26 pos b p v
  have hmul := weighted_invert ((frm) p) ((go) p.val) _ _ ht
  have hp₀ := congrFun (toRetained_physical x d n hn S hS hAb anchor D26 pos w R b) ((pp) p)
  have hv := DFunLike.congr_fun hp₀ v
  p053_kernel_application (finish_eq hv ((go) p.val ^ 2 • physicalTensor S R s ((pp) p) v))
    [h.trans hmul]

theorem forward_backward (s : (ZZ) r) (p : dep) (v : Fin r → Vt) :
    (TT) ((coreA) R ((rho) R s)) p.val v =
      (go) p.val ^ 2 • (TT) ((oldZ) s) p.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hs := forward_deep x d n hn S hS hAb anchor pos w R ((rho) R s) p v
  let u : Fin r → Model 4 := fun a => mfderiv (I₀) (𝓡 4) (mapP) ((ap) p) (v a)
  have hp₀ := congrFun (toRetained_physical x d n hn S hS hAb anchor D26 pos w R s) ((pp) p)
  have hv := DFunLike.congr_fun hp₀ u
  have hw := congrArg (fun a => (go) p.val • (frm) p a) hv
  have h := posted_cancel x d n hn S hS hAb anchor w.B D26 pos s p v
  have hmul := weighted_twice ((go) p.val) _ _ h
  p053_kernel_application (finish_eq hs ((go) p.val ^ 2 • (TT) ((oldZ) s) p.val v))
    [hw.trans hmul]

#print axioms forward_deep
#print axioms forward_small
#print axioms backward_outside
#print axioms backward_forward
#print axioms forward_backward

end Outgoing

end Knot036.Atlas
end
