import P043OutgoingColumnLinearMap
import P043CapSourceComponentLinearity
import P043CoreCapCylinderRoundtrip
import P043OriginalOutgoingPhysicalSource
import P043RotationCompactOriginalLinear
import P043RotationTwoBlockAlgebra
import P043N01CompactReceiver
import P043WeightedCompactOriginalRead
import P043WeightedCanonicalGlue
import P043WeightedChannelCores
import P043SourceLocalInversePrefixAssembly02
import P043SourceIncomingPhysicalReadPrefix
import P043CanonicalOutgoingColumnRead
import P043InverseOutgoingPhysicalColumn
import P043SourceLocalInversePhysicalEndsAssembly
import P043SourceLocalInversePhysicalEndsTail
import P043SourceLocalInversePhysical024
import P043SourceLocalInversePhysical025_026
import P043SourceLocalInversePhysical027
import P043GlobalCapCylinderPhysicalReadback
import P043SourceLocalInversePhysical028
import P043SourceLocalInversePhysical029_032
import P043SourceLocalInversePhysical033_039
import P043SourceLocalInversePhysical040_045
import P043SourceLocalInversePhysical046_050
import P043SourceLocalInversePhysical051_053
import P043SourceLocalInversePhysical061_062
import P043SourceLocalInversePhysical054_060
import P043SourceLocalInverseOutgoingColumnFinalAssembly
import P043SourceLocalInverseOriginalFactoryPrefix
import P043SourceLocalInverseOriginalTensorReadbacks
import P043SourceLocalInverseOriginalCompactCore
import P043SubmoduleLinearConstructor
import P043OriginalColumnScalarTransport
import K036OriginalColumnActions
import K036OriginalColumnLinear
import P043SourceLocalInverseOriginalColumnAssembly
import K036CapColumns
import K036IncomingMixedBand
import K036IncomingCapOnly
import K036OutgoingCapOnly
import K036CapSourceOriginalRead
import K036CylinderInverseForward
import K036CylinderForwardInverse
import K036IncomingCrossEnd
import K036OutgoingCrossEnd
import K036CylinderDiagonal
import K036IncomingField
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0

/-! Original helper P043RotationIncomingMixedCap; exact post-import bytes follow. -/
section SourceAssemblyPart8

/-! The incoming cap mixed identity on the literal physical N01 source
core. The actual band identity is extended through the native axis by
the preserved dense regular set; both zero regions use proved cutoffs. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037IncomingGeometry P037IncomingAuxiliary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
attribute [local instance] readBandField1 readBandField2 readBandField3
local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "R" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor
local notation "H" => fullCoordinate x d n S anchor hn w
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1) (delta mu : ℝ) (a0 : incomingCapBall)
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "Bg" => P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26 a0
local notation "G" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor w.B D26 delta mu delta mu

local notation "CapCover" => P043IncomingPhysicalAtlas.cover x d n
local notation "CapAdjoint" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 CapCover
local notation "CapOrdered" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 CapCover 1
local notation "CompactCap" => P043RotationQuotientAtlas.OrderedCore CapCover V0 CapAdjoint CapOrdered

private theorem incoming_eq_of_dense_known {M E V : Type*}
    [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace V] [T2Space V]
    (e : OpenPartialHomeomorph M E) (known : Set M) (hDense : Dense known)
    (l r : E → V) (hl : ContinuousOn l e.target) (hr : ContinuousOn r e.target)
    (hOutside : ∀ z : E, z∉e.target → l z=r z)
    (hKnown : ∀ z∈e.target, e.symm z∈known → l z=r z) :
    l=r := by
  funext z
  by_cases hz : z∈e.target
  · have hDenseTarget := KnotHolonomy.P043OriginalEndRegularDensity.chart_dense
      e known hDense e.target e.open_target (Subset.refl _)
    have hAgree : EqOn l r (e.target∩(e.target∩e.symm ⁻¹' known)) :=
      fun y hy => hKnown y hy.1 hy.2.2
    exact hAgree.of_subset_closure hl hr inter_subset_left hDenseTarget hz
  · exact hOutside z hz

private theorem incoming_cores_eq (left right : CompactCap)
    (hLeftZero : ∀ z : E4, (letI := ICS; fN ((R).symm z)=0) → left.val () z=0)
    (hRightZero : ∀ z : E4, (letI := ICS; fN ((R).symm z)=0) → right.val () z=0)
    (hKnown : ∀ z∈(H).target, (H).symm z∈O → left.val () z=right.val () z) :
    left=right := by
  letI := ICS
  have hLeft : ContinuousOn (fun z : E4 => left.val () z) (H).target :=
    (P043RotationQuotientAtlas.core_smooth CapCover V0 CapAdjoint CapOrdered left).continuous.continuousOn
  have hRight : ContinuousOn (fun z : E4 => right.val () z) (H).target :=
    (P043RotationQuotientAtlas.core_smooth CapCover V0 CapAdjoint CapOrdered right).continuous.continuousOn
  have hOutside (z : E4) (hz : z∉(H).target) : left.val () z=right.val () z := by
    have hf : fN ((R).symm z)=0 := by
      by_contra hNonzero
      have hCutoff : (R).symm z∈(F).target :=
        P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor w.B
          (subset_tsupport _ hNonzero)
      exact hz ((fullCoordinate_target x d n S anchor hn w z).mpr hCutoff)
    exact (hLeftZero z hf).trans (hRightZero z hf).symm
  have hEq := incoming_eq_of_dense_known (H).toOpenPartialHomeomorph O
    (P043OriginalIncomingCylinderLocal.known_dense x d n S hS anchor hn w)
    (fun z : E4 => left.val () z) (fun z : E4 => right.val () z) hLeft hRight hOutside hKnown
  apply NativeCompactCore.ext
  intro i z
  cases i
  exact congrFun hEq z


set_option synthInstance.maxHeartbeats 400000 in
theorem cap_from_original (s : OriginalCore S 1 R1) : Bg (Cf s)=TC (G s) := by
  p053_kernel_application (incoming_cores_eq x d n S hS hAb anchor hn w D26)
    [leftCapSection x d n S hS hAb pos anchor hR hn w D26 R1 a0 s,
     rightCapSection x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s,
     original_cap_zero_of_f x d n S hS hAb pos anchor hR hn w D26 R1 a0 s,
     P043CoreCapCylinderIncomingFieldRead.toCap_zero
       x d n hn S hS hAb anchor w.B D26 delta mu delta mu (G s),
     cap_from_original_known x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu a0 s]

#print axioms cap_from_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart8

end K036ReusedSlice0
