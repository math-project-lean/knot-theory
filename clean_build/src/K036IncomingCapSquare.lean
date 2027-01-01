import P053KernelApplication
import P043OutgoingColumnLinearMap
import P043CapSourceComponentLinearity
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
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 7000000
section P043SourceLocalInverseAssemblyPart3

/-! Original helper P043RotationCompactToOutgoingReadbacks; exact post-import bytes follow. -/
section SourceAssemblyPart8

/-! The actual compact cap column followed by its actual inverse column
is multiplication by g squared, with no contribution from the other cap. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsRoundtrip
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart incoming949_chart_exact)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open Geometry.GG02.Incoming809 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat
open P037IncomingGeometry P037IncomingAuxiliary P037NativeCapArrows
open P037OutgoingOriginalCap
open P043RotationNativeCoordinates P043RotationNativeLocalField
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "frame" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
variable (si : P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
  (so : P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)
local notation "compact" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 si so
local notation "data" => P043RotationCompactToIncoming.fullData x d n S hS hAb anchor hn w pos hR compact
local notation "idata" a => P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26 compact a
local notation "odata" => P043RotationCompactToOutgoing.core x d n S hS hAb anchor hn w pos hR D26 compact

theorem forward_data_incoming (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming949Chart x d n S hn a).domain) (v : Fin 1→E4) :
    (data).value (.inr (.inl a)) z v=
      g ((incoming949Chart x d n S hn a).projection z) • (frame).symm (si.val () z v) := by
  let i : Normalized809Index x d n S := .inr (.inl a)
  let scalar := g ((incoming949Chart x d n S hn a).projection z)
  have hData := P043RotationCompactToOriginal.fullData_read x d n S hS hAb anchor hn w pos hR compact i z v
  have hFull := congrArg (fun T : E4→L[ℝ]AdjointModel => T (v 0))
    (P043RotationCompactReadbacks.caps_full_one x d n S hS hAb anchor hn w pos hR D26 si so i z hz)
  have hCanonical := congrArg (fun T : E4→L[ℝ]AdjointModel => T (v 0))
    (P043RotationCanonicalSection.multipliedOne_on_source w.Q.D7.charts
      (P043RotationCompactCaps.source x d n S hS hAb anchor hn w pos hR D26 si so)
      g w.Q.g w.Q.D5 (.inr a) z hz)
  have hCap := P043RotationIncomingCapSource.one_apply n x d S hS hAb anchor D26 si a z (v 0)
  have hSlots : (fun _ : Fin 1 => v 0)=v := by
    funext k
    exact congrArg v (Subsingleton.elim 0 k)
  have hWeighted := congrArg (fun a : AdjointModel => scalar • a)
    (hCap.trans (congrArg (fun slots : Fin 1→E4 => (frame).symm (si.val () z slots)) hSlots))
  exact hData.trans (hFull.trans (hCanonical.trans hWeighted))


theorem incoming_square_on (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming949Chart x d n S hn a).domain) (v : Fin 1→E4) :
    (idata a).val () z v=
      g ((incoming949Chart x d n S hn a).projection z)^2 • si.val () z v := by
  let hCore := P043RotationCompactToIncoming.core_read
    x d n S hS hAb anchor hn w pos hR D26 a compact () z
  let hRead := DFunLike.congr_fun hCore v
  let hPoint := P043RotationIncomingCompactInverse.value_on n x d S hS hAb anchor hn
    w.Q.D7.charts.beta QF data a g z hz v
  let hForward := forward_data_incoming x d n S hS hAb anchor hn w pos hR D26 si so a z hz v
  let r := g ((incoming949Chart x d n S hn a).projection z)
  let u := si.val () z v
  let hScale := congrArg (fun q : AdjointModel => r • frame q) hForward
  let hMap := (map_smul frame r ((frame).symm u)).trans
    (congrArg (fun q => r • q) ((frame).apply_symm_apply u))
  let hTwice := (congrArg (fun q => r • q) hMap).trans
    ((smul_smul r r u).trans (congrArg (fun c : ℝ => c • u) (pow_two r).symm))
  p053_kernel_application (hRead.trans (hPoint.trans (hScale.trans hTwice))) []

local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "L" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "gi" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B

theorem incoming_square (a : incomingCapBall) (z : E4) (v : Fin 1→E4) : letI := ICS;
    (idata a).val () z v=gi ((L).symm z)^2 • si.val () z v := by
  letI := ICS
  by_cases hz : z∈(incoming949Chart x d n S hn a).domain
  · have hp : (L).symm z=capPoint x d (incoming863InverseChart a z) :=
      (P043RotationIncomingCapParameter.parameter_eq_radial_inverse x d w.B.gamma w.B.gamma_pos
        w.B.gamma_lt_width.le a z hz).symm
    let hCap := P043RotationIncomingCapCutoff.g_cap x d n S hn anchor w.B
      (incoming863InverseChart a z)
    let hG := (congrArg gi hp).trans hCap
    let hSq := congrArg (fun c : ℝ => c^2 • si.val () z v) hG
    let hOn := incoming_square_on x d n S hS hAb anchor hn w pos hR D26 si so a z hz v
    p053_kernel_application (hOn.trans hSq.symm) []
  · have hk : z∉P043RotationIncomingInverseSupport.supportSet x d n S hn anchor w.B :=
      fun hk=>hz (P043RotationIncomingInverseSupport.supportSet_domain x d n S hn anchor w.B a hk)
    have hp : (L).symm z∉range (capPoint x d) := by
      rintro ⟨b,hb⟩
      let hAt := radialDiffeomorph_cap x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le b
      let hEq := (hAt.symm.trans (congrArg L hb)).trans ((L).apply_symm_apply z)
      have hbmem : z∈(incomingCapBall : Set E4) :=
        Eq.mp (congrArg (fun y : E4 => y∈(incomingCapBall : Set E4)) hEq) b.property
      apply hz
      change z∈(incoming863InverseChart a).source
      exact Eq.mpr (congrArg (fun U : Set E4 => z∈U) (incoming949_chart_exact a).1) hbmem
    let hZero := DFunLike.congr_fun (P043RotationCompactToIncoming.core_zero
      x d n S hS hAb anchor hn w pos hR D26 compact a () z hk) v
    let hG := P043RotationCapCutoffZeros.incoming_outside x d n S hn anchor w.B ((L).symm z) hp
    let u := si.val () z v
    let hRight := congrArg (fun c : ℝ => c^2 • u) hG
    let hAux := congrArg (fun c : ℝ => c • u) (zero_pow (by decide : 2 ≠ 0))
    p053_kernel_application ((hZero.trans (ContinuousMultilinearMap.zero_apply v)).trans
      (hRight.trans (hAux.trans (zero_smul ℝ u))).symm) []

#print axioms incoming_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsRoundtrip

end
end SourceAssemblyPart8

end P043SourceLocalInverseAssemblyPart3

