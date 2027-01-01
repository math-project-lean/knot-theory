import P053KernelApplication
import K036CapSourceOriginalRead
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 6200000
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
set_option maxHeartbeats 6200000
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
local instance outerSection1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "V" => InitialFibre x d S hS hAb anchor
local instance outerSection2 : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance outerSection3 : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "frame" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
variable (si : P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
  (so : P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)
local notation "compact" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 si so
local notation "data" => P043RotationCompactToIncoming.fullData x d n S hS hAb anchor hn w pos hR compact
local notation "idata" a => P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26 compact a
local notation "odata" => P043RotationCompactToOutgoing.core x d n S hS hAb anchor hn w pos hR D26 compact

local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "OCS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance outerSection4 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance outerSection5 : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance outerSection6 : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "old" s => P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26 s
local notation "go" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS

theorem forward_data_outgoing (a : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn a).domain) (v : Fin 1→E4) : letI := OCS;
    (data).value (.inl a) z v=
      g ((outgoing809NormalizedChart x d n S hn a).projection z) •
        (frame).symm (localField x d S hS hAb anchor (𝓡 4) C cv (old so) (param a) z v) := by
  letI := OCS
  let i : Normalized809Index x d n S := .inl a
  let scalar := g ((outgoing809NormalizedChart x d n S hn a).projection z)
  have hData := P043RotationCompactToOriginal.fullData_read x d n S hS hAb anchor hn w pos hR compact i z v
  have hFull := congrArg (fun T : E4→L[ℝ]AdjointModel => T (v 0))
    (P043RotationCompactReadbacks.caps_full_one x d n S hS hAb anchor hn w pos hR D26 si so i z hz)
  have hCanonical := congrArg (fun T : E4→L[ℝ]AdjointModel => T (v 0))
    (P043RotationCanonicalSection.multipliedOne_on_source w.Q.D7.charts
      (P043RotationCompactCaps.source x d n S hS hAb anchor hn w pos hR D26 si so)
      g w.Q.g w.Q.D5 (.inl a) z hz)
  have hCap := P043RotationNativeSourceFields.one_apply x d S hS hAb anchor
    (𝓡 4) C cv (param a) (old so) z (v 0)
  have hSlots : (fun _ : Fin 1 => v 0)=v := by
    funext k
    exact congrArg v (Subsingleton.elim 0 k)
  have hWeighted := congrArg (fun a : AdjointModel => scalar • a)
    (hCap.trans (congrArg (fun slots : Fin 1→E4 =>
      (frame).symm (localField x d S hS hAb anchor (𝓡 4) C cv (old so) (param a) z slots)) hSlots))
  exact hData.trans (hFull.trans (hCanonical.trans hWeighted))


theorem outgoing_square_local (a : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn a).domain) (v : Fin 1→E4) : letI := OCS;
    localField x d S hS hAb anchor (𝓡 4) C cv (old odata) (param a) z v=
      g ((outgoing809NormalizedChart x d n S hn a).projection z)^2 •
        localField x d S hS hAb anchor (𝓡 4) C cv (old so) (param a) z v := by
  letI := OCS
  let hLift := P043RotationCompactToOutgoing.cap_oldCore_read
    x d n S hS hAb anchor hn w pos hR D26 compact
  let hRead := congrArg (fun t =>
    localField x d S hS hAb anchor (𝓡 4) C cv t (param a) z v) hLift
  let hPoint := P043RotationOutgoingInverse.oldCore_local_read x d n hn S hS hAb anchor w.B
    w.Q.D7.charts.beta QF
    (P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR compact)
    (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z) a z hz v
  let hForward := forward_data_outgoing x d n S hS hAb anchor hn w pos hR D26 si so a z hz v
  let r := g ((outgoing809NormalizedChart x d n S hn a).projection z)
  let u := localField x d S hS hAb anchor (𝓡 4) C cv (old so) (param a) z v
  let hScale := congrArg (fun q : AdjointModel => r • frame q) hForward
  let hMap := (map_smul frame r ((frame).symm u)).trans
    (congrArg (fun q => r • q) ((frame).apply_symm_apply u))
  let hTwice := (congrArg (fun q => r • q) hMap).trans
    ((smul_smul r r u).trans (congrArg (fun c : ℝ => c • u) (pow_two r).symm))
  p053_kernel_application (hRead.trans (hPoint.trans (hScale.trans hTwice))) []

theorem outgoing_cutoff_parameter (a : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn a).domain) : letI := OCS;
    go (param a z)=g ((outgoing809NormalizedChart x d n S hn a).projection z) := by
  letI := OCS
  let hParam := P043RotationOutgoingCapParameter.parameter_value x d n hn S anchor w.B hS a z
  let hCap := P043RotationOutgoingCapCutoff.g_cap x d n S hn anchor w.B hS
    (outgoingParameter x d n hn S a z)
  let hPost := P043RotationOutgoingInterior.parameter_projection x d n hn S a z hz
  p053_kernel_application ((congrArg (go) hParam).trans
    (hCap.trans (congrArg (g) hPost).symm)) []

theorem outgoing_square_parameter (a : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn a).domain) (v : Fin 1→E4) : letI := OCS;
    tangent x d S hS hAb anchor (𝓡 4) C cv (old odata) (param a z) v=
      go (param a z)^2 • tangent x d S hS hAb anchor (𝓡 4) C cv (old so) (param a z) v := by
  letI := OCS
  let A := param a
  have hs := P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS a z hz
  let slots : Fin 1→E4 := fun k => mfderiv (𝓡 4) (𝓡 4) A.symm (A z) (v k)
  have hzRead : A.symm (A z)=z := A.left_inv hs
  have hLeft := tangent_of_localField x d S hS hAb anchor (𝓡 4) C cv (old odata) A
    (A z) (A.map_source hs) v
  have hRight := tangent_of_localField x d S hS hAb anchor (𝓡 4) C cv (old so) A
    (A z) (A.map_source hs) v
  have hLeftPoint := congrArg
    (fun y : E4 => localField x d S hS hAb anchor (𝓡 4) C cv (old odata) A y slots) hzRead
  have hRightPoint := congrArg
    (fun y : E4 => localField x d S hS hAb anchor (𝓡 4) C cv (old so) A y slots) hzRead
  have hSquare := outgoing_square_local x d n S hS hAb anchor hn w pos hR D26 si so a z hz slots
  have hCut := outgoing_cutoff_parameter x d n S hS anchor hn w a z hz
  have hScale := congrArg₂ (fun c : ℝ => fun v : V => c^2 • v)
    hCut.symm (hRightPoint.symm.trans hRight.symm)
  exact hLeft.trans (hLeftPoint.trans (hSquare.trans hScale))


theorem outgoing_square (p : N) (v : Fin 1→E4) : letI := OCS;
    tangent x d S hS hAb anchor (𝓡 4) C cv (old odata) p v=
      go p^2 • tangent x d S hS hAb anchor (𝓡 4) C cv (old so) p v := by
  letI := OCS
  by_cases hp : p∈range (leftInclusion (outgoingActualNativeOverlap x d n hn))
  · obtain ⟨b,rfl⟩ := hp
    let a : actual962FullPiece x d n := b
    let z := normalizedCenter x d n hn S a
    have hz : z∈(outgoing809NormalizedChart x d n S hn a).domain :=
      normalizedCenter_mem x d n hn S a
    have he : param a z=leftInclusion (outgoingActualNativeOverlap x d n hn) b := by
      rw [P043RotationOutgoingCapParameter.parameter_value,
        outgoingParameter_point x d n hn S a z hz,
        normalizedPoint_at_center x d n hn S a]
      exact congrArg (leftInclusion (outgoingActualNativeOverlap x d n hn)) (Subtype.ext rfl)
    let hRead := outgoing_square_parameter x d n S hS hAb anchor hn w pos hR D26 si so a z hz v
    let hLeft := congrArg (fun q => tangent x d S hS hAb anchor (𝓡 4) C cv (old odata) q v) he
    let hRight := congrArg (fun q => go q^2 • tangent x d S hS hAb anchor (𝓡 4) C cv (old so) q v) he
    p053_kernel_application (hLeft.symm.trans (hRead.trans hRight)) []
  · let hLift := P043RotationCompactToOutgoing.cap_oldCore_read
      x d n S hS hAb anchor hn w pos hR D26 compact
    let hRead := congrArg (fun t => tangent x d S hS hAb anchor (𝓡 4) C cv t p v) hLift
    let hZero := P043RotationOutgoingInverse.oldCore_tangent_zero x d n hn S hS hAb anchor w.B
      w.Q.D7.charts.beta QF
      (P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR compact)
      (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z) p hp v
    let hG := P043RotationCapCutoffZeros.outgoing_outside x d n S hn anchor w.B hS p hp
    let u := tangent x d S hS hAb anchor (𝓡 4) C cv (old so) p v
    let hRight := congrArg (fun c : ℝ => c^2 • u) hG
    let hAux := congrArg (fun c : ℝ => c • u) (zero_pow (by decide : 2 ≠ 0))
    p053_kernel_application ((hRead.trans hZero).trans
      (hRight.trans (hAux.trans (zero_smul ℝ u))).symm) []

#print axioms outgoing_square_local
#print axioms outgoing_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsRoundtrip

end
end SourceAssemblyPart8

end P043SourceLocalInverseAssemblyPart3

