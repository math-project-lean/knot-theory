import K036CapSquareReads
import AtlasSquare
import CylinderToNativeCap
import AtlasDetect
import CylinderReturnSD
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
 (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
local notation "fZ" => fIncoming x d n S hn anchor w.B

theorem round_known (s : (ZZ) r) (p : Y) (hp : p ∈ knownA) (v : Fin r → Vt) :
    (TT) ((coreA) R ((rho) R s)) p v = (go) p ^ 2 • (TT) ((oldZ) s) p v := by
  by_cases ht : p.2 < 2
  · have hy : p.2 ≤ 2 + w.B.gamma / 3 :=
      ht.le.trans (le_add_of_nonneg_right (div_nonneg w.B.gamma_pos.le (by norm_num)))
    have h₁ := forward_small x d n hn S hS hAb anchor pos w hR tau R ((rho) R s) p hp ht v
    have h₂ := (incoming_lower x d n S hn anchor w.B p hy).2
    have he : (go) p ^ 2 = 0 := (congrArg (fun a : ℝ => a ^ 2) h₂).trans (by norm_num)
    have h₃ := (congrArg (fun a : ℝ => a • (TT) ((oldZ) s) p v) he).trans
      (zero_smul ℝ ((TT) ((oldZ) s) p v))
    exact h₁.trans h₃.symm
  · have hex := (deep_or_small x d n p hp).resolve_left ht
    have hmem : p ∈ (dep) :=
      Eq.mp (congrArg (fun y : Y => y ∈ (dep)) hex.choose_spec) hex.choose.property
    let q : dep := ⟨p, hmem⟩
    exact forward_backward x d n hn S hS hAb anchor D26 pos w hR tau R s q v

theorem pair_diagonal (a : OriginalCore S r R) (b c z : (ZZ) r)
    (ha : a = (rho) R z) (hb : (oldZ) b = (coreA) R a)
    (hc : ∀ p v, (TT) ((oldZ) c) p v = (fZ) p ^ 2 • (TT) ((oldZ) z) p v) :
    b + c = z := by
  subst a
  refine detect_sum x d n hn S hS hAb anchor D26 w b c z ?_ hc
  intro p hp v
  refine (congrArg (fun b₀ => (TT) b₀ p v) hb).trans ?_
  exact round_known x d n hn S hS hAb anchor D26 pos w hR tau R z p hp v

include pos in
theorem lift_vanish (a : OriginalCore S r R) (b : (ZZ) r)
    (ha : ∀ p : dep, physicalTensor S R a ((pp) p) = 0)
    (hb : (oldZ) b = (coreA) R a) : b = 0 := by
  apply detect_zero x d n hn S hS hAb anchor D26 w b
  intro p hp v
  refine (congrArg (fun b₀ => (TT) b₀ p v) hb).trans ?_
  rcases deep_or_small x d n p hp with ht | ⟨q,rfl⟩
  · exact forward_small x d n hn S hS hAb anchor pos w hR tau R a p hp ht v
  · letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    have h₁ := forward_deep x d n hn S hS hAb anchor pos w hR tau R a q v
    let u : Fin r → Model 4 := fun j => mfderiv (I₀) (𝓡 4) (mapP) ((ap) q) (v j)
    have h₂ := (DFunLike.congr_fun (ha q) u).trans (ContinuousMultilinearMap.zero_apply u)
    have he := (congrArg ((frm) q) h₂).trans (map_zero _)
    have he' := (congrArg (fun y => (go) q.val • y) he).trans (smul_zero _)
    k036_done h₁.trans he'

#print axioms round_known
#print axioms pair_diagonal
#print axioms lift_vanish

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
 (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
local notation "fZ" => fOutgoing x d n S hn anchor w.B

theorem round_known (s : (ZZ) r) (p : Y) (hp : p ∈ knownA) (v : Fin r → Vt) :
    (TT) ((coreA) R ((rho) R s)) p v = (go) p ^ 2 • (TT) ((oldZ) s) p v := by
  by_cases ht : p.2 < 2
  · have hy : p.2 ≤ 2 + w.B.gamma / 3 :=
      ht.le.trans (le_add_of_nonneg_right (div_nonneg w.B.gamma_pos.le (by norm_num)))
    have h₁ := forward_small x d n hn S hS hAb anchor pos w R ((rho) R s) p hp ht v
    have h₂ := (outgoing_lower x d n S hn anchor w.B p hy).2
    have he : (go) p ^ 2 = 0 := (congrArg (fun a : ℝ => a ^ 2) h₂).trans (by norm_num)
    have h₃ := (congrArg (fun a : ℝ => a • (TT) ((oldZ) s) p v) he).trans
      (zero_smul ℝ ((TT) ((oldZ) s) p v))
    exact h₁.trans h₃.symm
  · have hex := (deep_or_small x d n p hp).resolve_left ht
    have hmem : p ∈ (dep) :=
      Eq.mp (congrArg (fun y : Y => y ∈ (dep)) hex.choose_spec) hex.choose.property
    let q : dep := ⟨p, hmem⟩
    exact forward_backward x d n hn S hS hAb anchor D26 pos w R s q v

theorem pair_diagonal (a : OriginalCore S r R) (b c z : (ZZ) r)
    (ha : a = (rho) R z) (hb : (oldZ) b = (coreA) R a)
    (hc : ∀ p v, (TT) ((oldZ) c) p v = (fZ) p ^ 2 • (TT) ((oldZ) z) p v) :
    b + c = z := by
  subst a
  refine detect_sum x d n hn S hS hAb anchor D26 w b c z ?_ hc
  intro p hp v
  refine (congrArg (fun b₀ => (TT) b₀ p v) hb).trans ?_
  exact round_known x d n hn S hS hAb anchor D26 pos w R z p hp v

include pos in
theorem lift_vanish (a : OriginalCore S r R) (b : (ZZ) r)
    (ha : ∀ p : dep, physicalTensor S R a ((pp) p) = 0)
    (hb : (oldZ) b = (coreA) R a) : b = 0 := by
  apply detect_zero x d n hn S hS hAb anchor D26 w b
  intro p hp v
  refine (congrArg (fun b₀ => (TT) b₀ p v) hb).trans ?_
  rcases deep_or_small x d n p hp with ht | ⟨q,rfl⟩
  · exact forward_small x d n hn S hS hAb anchor pos w R a p hp ht v
  · letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    have h₁ := forward_deep x d n hn S hS hAb anchor pos w R a q v
    let u : Fin r → Model 4 := fun j => mfderiv (I₀) (𝓡 4) (mapP) ((ap) q) (v j)
    have h₂ := (DFunLike.congr_fun (ha q) u).trans (ContinuousMultilinearMap.zero_apply u)
    have he := (congrArg ((frm) q) h₂).trans (map_zero _)
    have he' := (congrArg (fun y => (go) q.val • y) he).trans (smul_zero _)
    k036_done h₁.trans he'

#print axioms round_known
#print axioms pair_diagonal
#print axioms lift_vanish

end Outgoing

end Knot036.Atlas
end
