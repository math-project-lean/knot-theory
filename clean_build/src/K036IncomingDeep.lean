import K036DeepInput
import K036IncomingZeroPhysical
import P043SourceLocalInverseAssembly
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000

section K036ReusedSlice0
/-! Original helper P043RotationIncomingMixedOriginal, with shared physical band instances. -/
section SourceAssemblyPart10


/-! The complete original-from-incoming-cap mixed identity on the
literal original native core, including both zero regions and the
complement of the actual incoming deep end. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre P037SameWitness P037OriginalFlat P037ActualNative
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043RotationNativeCoordinates P026Ordinary
open P043OriginalIncomingInverseGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (delta mu : ℝ)
local notation "IC" => P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26
local notation "OC" => P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Cg" b => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 b (0:OC)
local notation "GI" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "PI" => posting n x d S
local notation "fZ" => fIncoming x d n S hn anchor w.B
local notation "gZ" => gIncoming x d n S hn anchor w.B
local notation "V0" => InitialFibre x d S hS hAb anchor
attribute [local instance] inPhysicalBand1 inPhysicalBand2 inPhysicalBand3

private theorem deep_zero_at {T : Fin 1 → Type*} [∀ i, NormedAddCommGroup (T i)]
    [∀ i, NormedSpace ℝ (T i)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {left : ContinuousMultilinearMap ℝ T X}
    (hl : left = 0) (v : ∀ i, T i) : left v = 0 :=
  (DFunLike.congr_fun hl v).trans (ContinuousMultilinearMap.zero_apply v)

private theorem deep_zero_match {X : Type*} [Zero X] {left right mid : X}
    (hl : left = 0) (hr : right = mid) (hm : mid = 0) : left = right :=
  hl.trans (hr.trans hm).symm

theorem incoming_f_at_deep (p : deep) :
    fZ p.val=fA x d n S hn anchor w.B (PI p).val :=
  incoming_f_read x d n S hn anchor w.B
    (p.val.1,⟨p.val.2,lt_trans (show (0 : ℝ)<1 from zero_lt_one) p.property.2⟩)

theorem incoming_g_at_deep (p : deep) :
    gZ p.val=gA x d n S hn anchor w.B (PI p).val :=
  incoming_g_read x d n S hn anchor w.B
    (p.val.1,⟨p.val.2,lt_trans (show (0 : ℝ)<1 from zero_lt_one) p.property.2⟩)

theorem original_from_cap_physical (b : IC) (p : Complement S.completion) (v : Fin 1→Model 4) :
    physicalTensor S R1 (Af (Cg b)) p v=physicalTensor S R1 (GI (TZ b)) p v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  by_cases hp : p∈range PI
  · let q := hp.choose
    let hq := hp.choose_spec
    refine Eq.mp (congrArg (fun y : Complement S.completion =>
      physicalTensor S R1 (Af (Cg b)) y v = physicalTensor S R1 (GI (TZ b)) y v) hq) ?_
    have hDeep := P043OriginalIncomingPhysicalInverse.sourceLinear_deep
      x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu (TZ b) q v
    by_cases hf : fZ q.val=0
    · have hfA := (incoming_f_at_deep x d n S anchor hn w q).symm.trans hf
      have hLeft := backward_cap_physical_zero_of_f
        x d n S hS hAb pos anchor hn w hR D26 R1 b (PI q) hfA
      letI := P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
      let frame := fun value : V0 =>
        actualOriginalFrame S.bundle (PI q) (colour n x d S hS hAb anchor hR tau q value)
      have hCylinder := P043CoreCapCylinderIncomingFieldRead.toCylinder_field
        x d n hn S hS hAb anchor w.B D26 delta mu delta mu b q.val
        (fun a=>(derivative n x d S hS hn q).symm (v a))
      have hIncomingZero := hCylinder.trans (k036DeepScalarZero (X:=V0) hf)
      have hFrame := congrArg (fun value : V0 => gZ q.val • frame value) hIncomingZero
      have hColourZero := map_zero (colour n x d S hS hAb anchor hR tau q)
      have hFrameZero := (congrArg (actualOriginalFrame S.bundle (PI q)) hColourZero).trans
        (map_zero (actualOriginalFrame S.bundle (PI q)))
      have hScaledZero := (congrArg (fun value : ASDAdjoint.Fiber S.bundle (PI q) => gZ q.val • value) hFrameZero).trans
        (smul_zero (gZ q.val))
      p053_kernel_application (deep_zero_match (deep_zero_at hLeft v) hDeep)
        [hFrame.trans hScaledZero]
    by_cases hg : gZ q.val=0
    · have hgA := (incoming_g_at_deep x d n S anchor hn w q).symm.trans hg
      have hLeft := backward_cap_physical_zero_of_g
        x d n S hS hAb pos anchor hn w hR D26 R1 b (PI q) hgA
      exact deep_zero_match (deep_zero_at hLeft v) hDeep (k036DeepScalarZero hg)
    exact DFunLike.congr_fun
      (original_from_cap_deep_band x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu b q hf hg) v
  · have hLeft := backward_cap_physical_outside x d n S hS hAb pos anchor hn w hR D26 R1 b p hp
    have hRight := P043OriginalIncomingPhysicalInverse.sourceLinear_outside
      x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu (TZ b) p hp
    exact DFunLike.congr_fun (hLeft.trans hRight.symm) v

theorem original_from_cap (b : IC) : Af (Cg b)=GI (TZ b) := by
  refine KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R1 ?_
  funext p
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  exact original_from_cap_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu b p v

#print axioms original_from_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart10
end K036ReusedSlice0

