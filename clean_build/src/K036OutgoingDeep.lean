import K036OutgoingZeroPhysical
import K036DeepInput
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000

section K036ReusedSlice1


/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043RotationOutgoingMixedOriginal; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! The full original-from-outgoing-cap mixed source identity, proved
on the actual physical tensor and then on the whole original native core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG26CanonicalFibre P037SameWitness P037OriginalFlat P037ActualNative
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff P043RotationNativeCoordinates P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (delta mu : ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "IC" => P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26
local notation "OC" => P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Cg" b => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 (0:IC) b
local notation "GI" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "PO" => P043OriginalOutgoingInverseGeometry.posting x d n S
local notation "fZ" => fOutgoing x d n S hn anchor w.B
local notation "gZ" => gOutgoing x d n S hn anchor w.B
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem outgoing_f_at_deep (p : P043OriginalOutgoingInverseGeometry.deep x d n) :
    fZ p.val=fA x d n S hn anchor w.B (PO p).val := by
  have hPoint := P043OriginalOutgoingCylinderTensor.point_eq_source x d n S
    (P043OriginalOutgoingInverseGeometry.activePoint x d n p)
  have hCutoff := congrArg (fun q : Complement S.completion => fA x d n S hn anchor w.B q.val) hPoint
  have hRead := outgoing_f_read x d n S hn anchor w.B
    (p.val.1,⟨p.val.2,lt_trans (show (0 : ℝ)<1 from zero_lt_one) p.property.2⟩)
  exact hRead.trans hCutoff.symm

theorem original_from_cap_physical (b : OC) (p : Complement S.completion) (v : Fin 1→Model 4) :
    physicalTensor S R1 (Af (Cg b)) p v=physicalTensor S R1 (GI (TZ b)) p v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  by_cases hp : p∈range PO
  · let q := hp.choose
    let hq := hp.choose_spec
    refine Eq.mp (congrArg (fun y : Complement S.completion =>
      physicalTensor S R1 (Af (Cg b)) y v = physicalTensor S R1 (GI (TZ b)) y v) hq) ?_
    let frame := P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor
      (P043OriginalOutgoingInverseGeometry.activePoint x d n q)
    have hDeep := P043OriginalOutgoingPhysicalInverse.sourceLinear_deep
      x d n S hS hAb pos anchor hn w D26 R1 delta mu (TZ b) q v
    by_cases hf : fZ q.val=0
    · have hfA := (outgoing_f_at_deep x d n S anchor hn w q).symm.trans hf
      have hLeft := backward_cap_physical_zero_of_f
        x d n S hS hAb pos anchor hn w hR D26 R1 b (PO q) hfA
      have hCylinder := P043CoreCapCylinderOutgoingFieldRead.toCylinder_tangent
        x d n hn S hS hAb anchor w D26 delta mu delta mu b q.val
        (fun a=>(P043OriginalOutgoingInverseGeometry.derivative
          x d n hn S hS anchor w.B q).symm (v a))
      have hOutgoingZero := hCylinder.trans (k036DeepScalarZero (X:=V0) hf)
      have hFrame := congrArg (fun value : V0 => gZ q.val • frame value) hOutgoingZero
      have hFrameZero : gZ q.val • frame (0 : V0) = 0 := by simp only [map_zero,smul_zero]
      have hRight := hDeep.trans (hFrame.trans hFrameZero)
      exact ((DFunLike.congr_fun hLeft v).trans (ContinuousMultilinearMap.zero_apply v)).trans
        hRight.symm
    by_cases hg : gZ q.val=0
    · have hgA := (P043RotationOriginalEndPartition.outgoing_g_at_posting
        x d n S hn anchor w.B q).symm.trans hg
      have hLeft := backward_cap_physical_zero_of_g
        x d n S hS hAb pos anchor hn w hR D26 R1 b (PO q) hgA
      have hRight := hDeep.trans (k036DeepScalarZero hg)
      exact ((DFunLike.congr_fun hLeft v).trans (ContinuousMultilinearMap.zero_apply v)).trans
        hRight.symm
    exact original_from_cap_deep_band x d n S hS hAb pos anchor hn w hR D26 R1 delta mu b q hf hg v
  · have hLeft := backward_cap_physical_outside x d n S hS hAb pos anchor hn w hR D26 R1 b p hp
    have hRight := P043OriginalOutgoingPhysicalInverse.sourceLinear_outside
      x d n S hS hAb pos anchor hn w D26 R1 delta mu (TZ b) p hp
    exact DFunLike.congr_fun (hLeft.trans hRight.symm) v

theorem original_from_cap (b : OC) : Af (Cg b)=GI (TZ b) := by
  apply KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R1
  funext p
  apply ContinuousMultilinearMap.ext
  intro v
  exact original_from_cap_physical x d n S hS hAb pos anchor hn w hR D26 R1 delta mu b p v

#print axioms original_from_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed

end
end SourceAssemblyPart1

end K036ReusedSlice1
