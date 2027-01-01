import K036ExplicitApplication
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import CapTangentSquare
import CapClosedSquare

/-! The physical cap diagonal of the two original target maps. -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace Knot036.SelectedOutput

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceActualIncomingUnknotCollar001 SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037ActualNative P037OriginalFlat P037IncomingAuxiliary P037IncomingGeometry
open P037IncomingShort P037NativeAtlas P037OutgoingOriginalCap P037SameWitness
open P043RotationNativeCoordinates P043NativeEnergyIntegration
open Knot036.Atlas

private theorem join_cap_weights {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : ℝ} (hc : f^2 + g^2 = 1) {a b z : V}
    (ha : a = g^2 • z) (hb : b = f^2 • z) : a + b = z := by
  calc
    _ = g^2 • z + f^2 • z := congrArg₂ (fun a b : V => a+b) ha hb
    _ = _ := by rw [← add_smul, add_comm (g^2) (f^2), hc, one_smul]

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  [NeZero n] (D26 : GG26Data x d S hS hAb anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : NormedAddCommGroup (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.inner x d S hS hAb anchor

variable (di do₀ : ℝ)
  (nI : (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di (-di)).TargetCore)
  (nO : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 do₀ (-do₀)).TargetCore)

local notation "Qi" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di (-di)
local notation "Qo" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 do₀ (-do₀)
local notation "closedCore" => P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR
  D26 di (-di) do₀ (-do₀) nI nO
local notation "returnedI" => leftTarget x d n S hS hAb anchor hn w pos hR closedCore D26 di
local notation "returnedO" => rightTarget x d n S hS hAb anchor hn w pos hR closedCore D26 do₀

section Incoming

local notation "iCS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "radial" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "ifCut" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "igCut" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "iCore" q:arg => P043RotationIncomingEnergy.QuotientCore x d n S hS hAb anchor D26 q
local notation "Ki" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder
  x d n hn S hS hAb anchor w.B D26 di (-di) di (-di)
local notation "Ji" => Knot036.Back.Incoming.fromCylinder x d n hn S hS hAb anchor w.B D26 di


private theorem incoming_recombine {q : ℕ} (a b c : iCore q)
    (hG : letI := iCS
      ∀ (z : E4) (v : Fin q → E4), a.val () z v = igCut ((radial).symm z)^2 • c.val () z v)
    (hF : letI := iCS
      ∀ (z : E4) (v : Fin q → E4), b.val () z v = ifCut ((radial).symm z)^2 • c.val () z v) :
    a + b = c := by
  letI := iCS
  apply NativeCompactCore.ext
  intro i z
  cases i
  apply ContinuousMultilinearMap.ext
  intro v
  change a.val () z v + b.val () z v = c.val () z v
  exact join_cap_weights
    (P043RotationIncomingCapCutoff.circle x d n S hn anchor w.B ((radial).symm z))
    (hG z v) (hF z v)


/-- The original left physical cap is recovered by the closed and cylinder contributions. -/
theorem left_cap_diagonal :
    returnedI + Ji (runLinear Ki nI) = nI := by
  letI := iCS
  let a := returnedI
  let b := k036_call (Ji) [runLinear Ki nI]
  let hg₀ := k036_call
    (incoming_cap_square_zero x d n S hS hAb anchor hn w pos hR D26 di do₀) [nI, nO]
  let hg₂ := k036_call
    (incoming_cap_square_two x d n S hS hAb anchor hn w pos hR D26 di do₀) [nI, nO]
  let hf := k036_call
    (Knot036.Back.Incoming.cap_roundtrip_field x d n hn S hS hAb anchor w.B D26 di) [nI]
  let hzero := k036_call (incoming_recombine x d n S hS hAb anchor hn w D26 (q := 0))
    [a.1, b.1, nI.1, hg₀, fun z : E4 => (hf z).1]
  let readTwo := targetTwo (Qi)
  let htwo := k036_call (incoming_recombine x d n S hS hAb anchor hn w D26 (q := 2))
    [readTwo a.2, readTwo b.2, readTwo nI.2, hg₂, fun z : E4 => (hf z).2]
  let hadd := readTwo.map_add a.2 b.2
  p053_kernel_application (Knot036.Back.ext_target (Qi)) [a + b, nI, hzero, hadd.trans htwo]

end Incoming

section Outgoing

local notation "O" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local notation "oCS" =>
  P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) := outgoingAuxiliary_hausdorff x d
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

local notation "oCharts" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "oCover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "oBase" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "oZero" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "oAdd" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "oOrbit" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS
local notation "oData" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "ofCut" => P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS
local notation "ogCut" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "oCore" q:arg => P043RotationOutgoingRefinementEnergy.QuotientCore x d n hn S hS hAb anchor w.B D26 q
local notation "oOld" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "oTan" => tangent x d S hS hAb anchor (𝓡 4) oCharts oCover
local notation "Ko" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder
  x d n hn S hS hAb anchor w.B D26 do₀ (-do₀) do₀ (-do₀)
local notation "Jo" => Knot036.Back.Outgoing.fromCylinder x d n hn S hS hAb anchor w.B D26 do₀


private theorem outgoing_recombine {q : ℕ} (a b c : oCore q)
    (hG : letI := oCS
      ∀ (p : O) (v : Fin q → E4), oTan (oOld a) p v = ogCut p^2 • oTan (oOld c) p v)
    (hF : letI := oCS
      ∀ (p : O) (v : Fin q → E4), oTan (oOld b) p v = ofCut p^2 • oTan (oOld c) p v) :
    a+b = c := by
  letI := oCS
  apply Knot036.Back.Outgoing.upN_injective x d n hn S hS hAb anchor w.B D26 q
  have hAdd : oOld (a+b) = oOld a + oOld b := by
    k036_done map_add (P043CoreCapCylinderRefinementTarget.upOrdered x d S hS hAb anchor D26
      (𝓡 4) oCharts oCover oBase oZero oAdd oOrbit oData q) a b
  refine hAdd.trans ?_
  apply P043RotationPartialCopy.core_eq_of_tangent_eq x d S hS hAb anchor (𝓡 4) oCharts oCover
  intro p v
  -- After evaluation at p and v, tangent addition is definitional.
  exact join_cap_weights (P043RotationOutgoingCapCutoff.circle x d n S hn anchor w.B hS p)
    (hG p v) (hF p v)


/-- The original right physical cap is recovered by the closed and cylinder contributions. -/
theorem right_cap_diagonal :
    returnedO + Jo (runLinear Ko nO) = nO := by
  letI := oCS
  let a := returnedO
  let b := k036_call (Jo) [runLinear Ko nO]
  let hg₀ := k036_call
    (outgoing_cap_square_zero x d n S hS hAb anchor hn w pos hR D26 di do₀) [nI, nO]
  let hg₂ := k036_call
    (outgoing_cap_square_two x d n S hS hAb anchor hn w pos hR D26 di do₀) [nI, nO]
  let hf := k036_call
    (Knot036.Back.Outgoing.cap_roundtrip_tangent x d n hn S hS hAb anchor w.B D26 do₀) [nO]
  let hzero := k036_call (outgoing_recombine x d n S hS hAb anchor hn w D26 (q := 0))
    [a.1, b.1, nO.1, hg₀, fun p : O => (hf p).1]
  let readTwo := targetTwo (Qo)
  let htwo := k036_call (outgoing_recombine x d n S hS hAb anchor hn w D26 (q := 2))
    [readTwo a.2, readTwo b.2, readTwo nO.2, hg₂, fun p : O => (hf p).2]
  let hadd := readTwo.map_add a.2 b.2
  p053_kernel_application (Knot036.Back.ext_target (Qo)) [a + b, nO, hzero, hadd.trans htwo]

end Outgoing

#print axioms left_cap_diagonal
#print axioms right_cap_diagonal

end Knot036.SelectedOutput

end
