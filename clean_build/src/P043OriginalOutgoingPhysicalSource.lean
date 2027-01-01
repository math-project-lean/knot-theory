import P043OriginalOutgoingSignedLinearRead
import P043LinearEquivCompRead
import P043RotationRestrictedSigned
import P043RotationLocalSignedCore
import P043OutgoingCylinderChannel
import P043CoreCapCylinderPhysicalSource


/-! The original outgoing SOURCE forward term lands in the literal N01
physical quotient channel through its proved signed full native core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative
open P039FlatSignedSource
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "h0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ht" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B
local notation "g0" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B
local notation "g1" => P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor w.B
local notation "channel" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26

def cylinderEquivalence (delta mu : ℝ) :
    SignedCore x d S hS hAb anchor D26 J C cv F≃ₗ[ℝ](channel delta mu).SourceCore :=
  P043CoreCapCylinderPhysicalSource.Outgoing.cylinderEquivalence
    x d n hn S hS hAb anchor w.B D26 delta mu

def sourceLinear
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
    (delta mu : ℝ) : OriginalCore S 1 R1→ₗ[ℝ](channel delta mu).SourceCore :=
  (cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).toLinearMap.comp
    (P043OriginalOutgoingCylinderCore.signedLinear x d n S hS hAb hPositive anchor hn w D26 R1)


abbrev source_lift_read
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
    (delta mu : ℝ) (s : OriginalCore S 1 R1) :=
  P043LinearEquivCompRead.read_comp
    (cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu)
    (P043OriginalOutgoingCylinderCore.signedLinear x d n S hS hAb hPositive anchor hn w D26 R1)
    (P043OriginalOutgoingCylinderCore.signedCore x d n S hS hAb hPositive anchor hn w D26 R1)
    (P043OriginalOutgoingCylinderCore.signedLinear_apply x d n S hS hAb hPositive anchor hn w D26 R1)
    (signedInclusion x d S hS hAb anchor D26 J C cv F)
    (P043OriginalOutgoingCylinderCore.core x d n S hS hAb hPositive anchor hn w R1)
    (P043OriginalOutgoingCylinderCore.signedCore_read x d n S hS hAb hPositive anchor hn w D26 R1) s

abbrev source_tangent_read
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
    (delta mu : ℝ) (s : OriginalCore S 1 R1) (p : OutgoingCylinder x d n)
    (hp : p∈P043OriginalOutgoingCylinderLocal.known x d n) (v : Fin 1→BoundaryCoord×ℝ) :=
  (congrArg (fun c => P043RotationNativeCoordinates.tangent x d S hS hAb anchor J C cv c p v)
    (source_lift_read x d n S hS hAb hPositive anchor hn w D26 R1 delta mu s)).trans
      (P043OriginalOutgoingCylinderCore.core_tangent_read
        x d n S hS hAb hPositive anchor hn w R1 s p hp v)

/-! Every original public API is checked in the same arbitrary context.
The inferred proof abbreviations retain the original names and binders. -/
section OriginalApiChecks
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ) (s : OriginalCore S 1 R1)
  (p : OutgoingCylinder x d n) (hp : p∈P043OriginalOutgoingCylinderLocal.known x d n)
  (v : Fin 1→BoundaryCoord×ℝ)
#check ((cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu) :
    SignedCore x d S hS hAb anchor D26 J C cv F≃ₗ[ℝ](channel delta mu).SourceCore)
#check ((sourceLinear x d n S hS hAb hPositive anchor hn w D26 R1 delta mu) : OriginalCore S 1 R1→ₗ[ℝ](channel delta mu).SourceCore)
#check ((source_lift_read x d n S hS hAb hPositive anchor hn w D26 R1 delta mu s) :
    signedInclusion x d S hS hAb anchor D26 J C cv F
      ((cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm
        (sourceLinear x d n S hS hAb hPositive anchor hn w D26 R1 delta mu s))=
      P043OriginalOutgoingCylinderCore.core x d n S hS hAb hPositive anchor hn w R1 s)
#check ((source_tangent_read x d n S hS hAb hPositive anchor hn w D26 R1 delta mu s p hp v) :
    P043RotationNativeCoordinates.tangent x d S hS hAb anchor J C cv
      (signedInclusion x d S hS hAb anchor D26 J C cv F
        ((cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm
          (sourceLinear x d n S hS hAb hPositive anchor hn w D26 R1 delta mu s))) p v=
      P043OriginalOutgoingCylinderTensor.tensor x d n S hS hAb anchor R1 s hn w.B p v)
end OriginalApiChecks

#print axioms sourceLinear
#print axioms source_lift_read
#print axioms source_tangent_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward

/-! Pre-publication all-local recursive audit. The final serialized-object,
source-free import and complete original-caller audits remain separate gates. -/
run_cmd do
  let env := (← Lean.getEnv).setExporting false
  let infos ← env.getLocalConstantInfos (skipTheoremSubDecls := false)
  let names := infos.map (fun ci => ci.name)
  for required in #[``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward.cylinderEquivalence,
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward.sourceLinear,
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward.source_lift_read,
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward.source_tangent_read] do
    unless names.contains required do
      throwError "Physical-source audit omitted an original public declaration: {required}"
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut badNames : Array Lean.Name := #[]
  for ci in infos do
    let axs ← Lean.collectAxioms ci.name
    let bad := axs.filter (fun a => !allowed.contains a)
    let record := Lean.Json.mkObj [
      ("declaration", Lean.toJson ci.name.toString),
      ("axioms", Lean.toJson (axs.toList.map Lean.Name.toString)),
      ("forbidden", Lean.toJson (bad.toList.map Lean.Name.toString))]
    IO.println ("P043_PHYSICAL_SOURCE_ALL_LOCAL_AXIOMS " ++ record.compress)
    if !bad.isEmpty then badNames := badNames.push ci.name
  IO.println ("P043_PHYSICAL_SOURCE_ALL_LOCAL_COUNT " ++ toString names.size)
  unless badNames.isEmpty do
    throwError "Physical-source declarations have forbidden recursive axioms: {badNames}"
  IO.println "P043_PHYSICAL_SOURCE_ALL_LOCAL_AXIOMS_OK"
