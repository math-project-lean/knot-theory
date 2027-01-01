import K036CapColumns
import K036IncomingMixedBand
import K036CapSourceOriginalRead
import K036OutgoingCapOnly
import K036IncomingCapOnly
import K036IncomingCrossEnd
import K036OutgoingCrossEnd
import K036CylinderDiagonal
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
/-! Original helper P043RotationIncomingMixedOriginalZero; exact post-import bytes follow. -/
section SourceAssemblyPart9


/-! The original inverse of the incoming cap column vanishes outside
the actual incoming deep end and wherever either actual weight is zero. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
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
local instance inZeroPhysical1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "IC" => P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26
local notation "OC" => P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Cg" b => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 b (0:OC)
local notation "PO" => P043OriginalIncomingInverseGeometry.posting n x d S
local notation "fA0" => fA x d n S hn anchor w.B
local notation "gA0" => gA x d n S hn anchor w.B

theorem backward_cap_physical_zero_of_f (b : IC) (p : Complement S.completion)
    (hf : fA0 p.val=0) : physicalTensor S R1 (Af (Cg b)) p=0 := by
  have hPhysical := congrFun
    (P043RotationCompactToOriginal.core_physical x d n S hS hAb anchor hn w pos hR (Cg b) R1) p
  exact hPhysical.trans (P043RotationTensorWeighted.tensor_zero x d n S hn w.B.D.charts _
    (P043RotationCompactToOriginal.transportedData x d n S hS hAb anchor hn w pos hR (Cg b)) fA0 p hf)

theorem backward_cap_physical_zero_of_g (b : IC) (p : Complement S.completion)
    (hg : gA0 p.val=0) : physicalTensor S R1 (Af (Cg b)) p=0 := by
  refine P043RotationTensorDescentZero.compact_inverse_physical_zero_of
    x d n S hn hS hAb anchor w pos hR (Cg b) R1 p ?_
  intro q a z hz he
  let projection := P043OrdinaryPhysicalCoverage.point_projection x d n S
    w.Q.D7.charts.beta q a z hz
  let r := projection.choose
  let hr := projection.choose_spec.1
  let hproj := projection.choose_spec.2
  have hprojCopy :
      (OriginalFrame809.retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z =
        GG39bOriginalNative.copy x d n S r := hproj
  have hscalar : gC x d n S hn anchor w.B
      ((OriginalFrame809.retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z)=0 :=
    (congrArg (gC x d n S hn anchor w.B) hprojCopy).trans
      ((original_g_read x d n S hn anchor w.B r).symm.trans
        ((congrArg gA0 (hr.trans (congrArg Subtype.val he))).trans hg))
  exact P043RotationCompactReadbacks.caps_full_data_zero x d n S hS hAb anchor hn w pos hR D26
    b (0:OC) (.inr (.inr (.inr ⟨q,a⟩))) z hz hscalar

theorem backward_cap_physical_outside (b : IC) (p : Complement S.completion)
    (hp : p∉range PO) : physicalTensor S R1 (Af (Cg b)) p=0 := by
  refine P043RotationTensorDescentZero.compact_inverse_physical_zero_of
    x d n S hn hS hAb anchor w pos hR (Cg b) R1 p ?_
  intro q a z hz he
  refine P043RotationIncomingCapOnly.fullData_zero_outside x d n S hS hAb anchor hn w pos hR D26 b
    (.inr (.inr (.inr ⟨q,a⟩))) z hz ?_
  intro hi
  let projection := P043OrdinaryPhysicalCoverage.point_projection x d n S
    w.Q.D7.charts.beta q a z hz
  let r := projection.choose
  let hr := projection.choose_spec.1
  let hproj := projection.choose_spec.2
  have hprojCopy :
      (OriginalFrame809.retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z =
        GG39bOriginalNative.copy x d n S r := hproj
  have hi' : GG39bOriginalNative.copy x d n S r∈
      range (P043RotationActualCapSupports.incoming x d n S) :=
    Eq.mp (congrArg (fun t : ActualTwoCapAttachment x d S.completion =>
      t∈range (P043RotationActualCapSupports.incoming x d n S)) hprojCopy) hi
  have hgeom := P043OriginalCapRangeGeometry.incoming x d n S r hi'
  have hpoint : r.val=p.val := hr.trans (congrArg Subtype.val he)
  have hPost := (P043OriginalIncomingInverseGeometry.posting_range_iff n x d S p).mpr
  exact hp (hPost (Eq.mp (congrArg (fun t : Completion.Ambient d.disk =>
    t∈actualEndOpen S.completion false ∧ 1<actualAttachedTime d.disk t) hpoint) hgeom))

#print axioms backward_cap_physical_zero_of_g
#print axioms backward_cap_physical_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart9
end K036ReusedSlice0
