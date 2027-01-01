import K036CylinderActiveInverse

set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section P043SourceWholeInverseAssemblyPart2


/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043OriginalOutgoingSourceRoundtrip; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! Both actual outgoing SOURCE g-column compositions. The canonical
physical frame and genuine posting differential cancel in every slot;
the whole native result is the square of the original cutoff. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingSourceRoundtrip
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalOutgoingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ)
local notation "Y" => OutgoingBoundary x d n
local instance knownOrderSpace : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance knownOrderAtlas : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "channel" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "forward" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "backward" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "liftCore" => P043OriginalOutgoingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu
local notation "g" => gOutgoing x d n S hn anchor w.B

theorem forward_inverse_known (s : (channel).SourceCore) (p : Y×ℝ) (hp : p∈O) :
    tangent x d S hS hAb anchor J C cv (liftCore (forward (backward s))) p=
      (g p)^2 • tangent x d S hS hAb anchor J C cv (liftCore s) p := by
  apply ContinuousMultilinearMap.ext
  intro v
  by_cases hlo : p.2<2
  · have ht : p.2≤2+w.B.gamma/3 := by have hg : 0<w.B.gamma := w.B.gamma_pos;linarith
    let hRead := P043OriginalOutgoingPhysicalForward.source_tangent_read
      x d n S hS hAb pos anchor hn w D26 R1 delta mu (backward s) p hp v
    let hLow := DFunLike.congr_fun
      (P043OriginalOutgoingCylinderTensor.tensor_low x d n S hS hAb anchor R1
        (backward s) hn w.B p ht) v
    let hScalar := (outgoing_lower x d n S hn anchor w.B p ht).2
    let T := tangent x d S hS hAb anchor J C cv (liftCore s) p
    let hRight := congrArg (fun c : ℝ => c ^ 2 • T v) hScalar
    exact (hRead.trans (hLow.trans (ContinuousMultilinearMap.zero_apply _))).trans
      (hRight.trans ((congrArg (fun c : ℝ => c • T v)
        (zero_pow (by decide : 2 ≠ 0))).trans (zero_smul ℝ (T v)))).symm
  · have hreg : p.1.val.2∉range d.representative := hp.resolve_left hlo
    have ht : 1<p.2 := by have hh:=le_of_not_gt hlo;linarith
    exact forward_inverse_deep x d n S hS hAb pos anchor hn w D26 R1 delta mu s ⟨p,hreg,ht⟩ v

theorem forward_inverse_tangent (s : (channel).SourceCore) (p : Y×ℝ) :
    tangent x d S hS hAb anchor J C cv (liftCore (forward (backward s))) p=
      (g p)^2 • tangent x d S hS hAb anchor J C cv (liftCore s) p := by
  exact P043NativeCoreDenseWeight.tangent_read x d S hS hAb anchor J C cv O
    (P043OriginalOutgoingCylinderCore.chart_dense x d n S hS anchor hn w)
    (liftCore s) (liftCore (forward (backward s))) (fun p=>(g p)^2)
    ((outgoing_g_smooth x d n S hn anchor w.B hS).continuous.pow 2)
    (forward_inverse_known x d n S hS hAb pos anchor hn w D26 R1 delta mu s) p

#print axioms forward_inverse_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingSourceRoundtrip

end
end SourceAssemblyPart1
end P043SourceWholeInverseAssemblyPart2
end K036ReusedSlice0
