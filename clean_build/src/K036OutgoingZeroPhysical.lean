import K036CapColumns
import K036CapSourceOriginalRead
import K036OutgoingCapOnly
import K036IncomingCapOnly
import K036IncomingCrossEnd
import K036OutgoingCrossEnd
import K036CylinderDiagonal
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 240000

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section SourceAssemblyPart12

/-! The original inverse of the outgoing cap column vanishes outside
the actual outgoing deep end and wherever either actual weight is zero. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open Geometry.GG02.OriginalFrame809
open SourceActualTwoCapEndFrame
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing (rightInclusion)
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P026Ordinary
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
local instance outZero1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "IC" => P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26
local notation "OC" => P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Cg" b => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 (0:IC) b
local notation "PO" => P043OriginalOutgoingInverseGeometry.posting x d n S
local notation "fA0" => fA x d n S hn anchor w.B
local notation "gA0" => gA x d n S hn anchor w.B

theorem backward_cap_physical_zero_of_f (b : OC) (p : Complement S.completion)
    (hf : fA0 p.val=0) : physicalTensor S R1 (Af (Cg b)) p=0 := by
  have hRead := P043RotationCompactToOriginal.core_physical
    x d n S hS hAb anchor hn w pos hR (Cg b) R1
  exact (congrArg (fun T : CovariantTensor S.bundle 1 => T p) hRead).trans
    (P043RotationTensorWeighted.tensor_zero x d n S hn w.B.D.charts _ _ fA0 p hf)

theorem backward_cap_physical_zero_of_g (b : OC) (p : Complement S.completion)
    (hg : gA0 p.val=0) : physicalTensor S R1 (Af (Cg b)) p=0 := by
  apply P043RotationTensorDescentZero.compact_inverse_physical_zero_of
    x d n S hn hS hAb anchor w pos hR (Cg b) R1 p
  intro q a z hz he
  obtain ⟨r,hr,hproj⟩ := P043OrdinaryPhysicalCoverage.point_projection x d n S
    w.Q.D7.charts.beta q a z hz
  have hscalar : gC x d n S hn anchor w.B
      ((retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z)=0 := by
    have hCopy := congrArg (gC x d n S hn anchor w.B) hproj
    exact hCopy.trans ((original_g_read x d n S hn anchor w.B r).symm.trans
      ((congrArg gA0 (hr.trans (congrArg Subtype.val he))).trans hg))
  exact P043RotationCompactReadbacks.caps_full_data_zero x d n S hS hAb anchor hn w pos hR D26
    (0:IC) b (.inr (.inr (.inr ⟨q,a⟩))) z hz hscalar

theorem backward_cap_physical_outside (b : OC) (p : Complement S.completion)
    (hp : p∉range PO) : physicalTensor S R1 (Af (Cg b)) p=0 := by
  apply P043RotationTensorDescentZero.compact_inverse_physical_zero_of
    x d n S hn hS hAb anchor w pos hR (Cg b) R1 p
  intro q a z hz he
  apply P043RotationOutgoingCapOnly.fullData_zero_outside x d n S hS hAb anchor hn w pos hR D26 b
    (.inr (.inr (.inr ⟨q,a⟩))) z hz
  intro hi
  obtain ⟨r,hr,hproj⟩ := P043OrdinaryPhysicalCoverage.point_projection x d n S
    w.Q.D7.charts.beta q a z hz
  have hi' : GG39bOriginalNative.copy x d n S r∈
      range (P043RotationActualCapSupports.outgoing x d n S) :=
    (congrArg (fun y : ActualTwoCapAttachment x d S.completion =>
      y∈range (P043RotationActualCapSupports.outgoing x d n S)) hproj).mp hi
  have hgeom := P043OriginalCapRangeGeometry.outgoing x d n S r hi'
  have hpoint : r.val=p.val := hr.trans (congrArg Subtype.val he)
  apply hp
  apply (P043RotationOriginalEndPartition.outgoing_range_iff x d n S p).mpr
  exact (congrArg (fun y : Completion.Ambient d.disk =>
    y∈actualEndOpen S.completion true ∧ 1<actualAttachedTime d.disk y) hpoint).mp hgeom

#print axioms backward_cap_physical_zero_of_g
#print axioms backward_cap_physical_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed

end
end SourceAssemblyPart12
end K036ReusedSlice0
