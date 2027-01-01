import K036IncomingConstantRead
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
section SourceAssemblyPart12


/-! The incoming original-from-cap mixed identity on the actual open
transition band. Both columns use the preserved canonical cap reading,
the original connection frame, and the true posting derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037IncomingAuxiliary P037IncomingGeometry P037MetricGluing P026Ordinary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor P043OriginalIncomingInverseGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (delta mu : ℝ)
local notation "CS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "IC" => P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26
local notation "OC" => P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Cg" b => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 b (0:OC)
local notation "GI" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
local notation "fZ" => fIncoming x d n S hn anchor w.B
local notation "gZ" => gIncoming x d n S hn anchor w.B

attribute [local instance] inPhysicalBand1 inPhysicalBand2 inPhysicalBand3

private theorem slot_agreement {T V : Type*} (left right : (Fin 1 → T) → V) (value : T → V)
    (hl : ∀ d, left (fun _ => d) = value d)
    (hr : ∀ d, right (fun _ => d) = value d) (v : Fin 1 → T) : left v = right v := by
  have hv : v = (fun _ => v 0) := funext (fun i => congrArg v (Subsingleton.elim i 0))
  exact (congrArg left hv).trans ((hl (v 0)).trans
    ((hr (v 0)).symm.trans (congrArg right hv).symm))

private theorem cap_regular_band (b : IC) (p : deep)
    (hf : fZ p.val≠0) (hg : gZ p.val≠0) (v : Fin 1 → Model 3 × ℝ) :
    regularTensor x d n S hS hAb anchor hR tau R1 (Af (Cg b)) (activePoint p) v =
    regularTensor x d n S hS hAb anchor hR tau R1 (GI (TZ b)) (activePoint p) v := by
  letI := CS
  let left := fun a : Fin 1→Model 3×ℝ =>
    regularTensor x d n S hS hAb anchor hR tau R1 (Af (Cg b)) (activePoint p) a
  let right := fun a : Fin 1→Model 3×ℝ =>
    regularTensor x d n S hS hAb anchor hR tau R1 (GI (TZ b)) (activePoint p) a
  let value := fun d0 : Model 3 × ℝ =>
    fZ p.val • gZ p.val • b.val () (L p.val)
      (fun _ : Fin 1 => mfderiv SphereTimeModel (𝓡 4) L p.val d0)
  p053_kernel_application (slot_agreement (T := Model 3 × ℝ)
      (V := InitialFibre x d S hS hAb anchor))
    [left, right, value,
     backward_cap_native_band x d n S hS hAb pos anchor hR tau hn w D26 R1 b (activePoint p) hf hg,
     backward_cap_cylinder_band x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu b p hf hg, v]

set_option maxHeartbeats 3200000 in
theorem original_from_cap_deep_band (b : IC) (p : deep)
    (hf : fZ p.val≠0) (hg : gZ p.val≠0) :
    physicalTensor S R1 (Af (Cg b)) (posting n x d S p)=
      physicalTensor S R1 (GI (TZ b)) (posting n x d S p) := by
  letI := CS
  p053_kernel_application (P043OriginalIncomingInverseRead.physical_eq_of_regular
    x d n S hS hAb anchor hR tau R1)
    [Af (Cg b), GI (TZ b), p,
     cap_regular_band x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu b p hf hg]

#print axioms backward_cap_native_band
#print axioms original_from_cap_deep_band
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart12

