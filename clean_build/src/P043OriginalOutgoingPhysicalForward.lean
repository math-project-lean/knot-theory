import P043OriginalOutgoingPhysicalSource
import P043OriginalOutgoingCylinderTarget
import P043CoreCapCylinderRefinementTarget
import P043CoreCapCylinderRefinementTargetMonoid


/-! The original outgoing A-to-D forward terms land in the literal N01
physical quotient channel. Every all-centre quotient chart retains the
same signed scalar, one-form and genuine self-dual two-form readings. -/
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
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative P037Hodge P037BandFields
open P039FlatSignedSource
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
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


def targetLinear
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (delta mu : ℝ) : (OriginalCore S 0 R0×SelfDualCore S hS Ra)→ₗ[ℝ](channel delta mu).TargetCore := by
  have hDescent := P043CoreCapCylinderRefinementTargetMonoid.descendLinear x d S hS hAb anchor D26 J C cv F h0 ha ht D
    g0 g1 (fun _ _=>rfl)
    (P043OriginalOutgoingCylinderTarget.targetLinear x d n S hS hAb hPositive anchor hn w Ra R2 R0)
    (P043OriginalOutgoingCylinderTarget.target_scalar_signed x d n S hS hAb hPositive anchor hn w Ra R2 R0 D26)
    (P043OriginalOutgoingCylinderTarget.target_two_signed x d n S hS hAb hPositive anchor hn w Ra R2 R0 D26)
  dsimp (config := { instances := true }) only [P043OutgoingCylinderChannel.channel,
    P043LocalPhysicalChannel.channel,
    P036OriginalTargetDensity.OriginalNativeAnalyticChannel.TargetCore,
    P036OriginalTargetDensity.OriginalNativeAnalyticChannel.topology,
    P036OriginalTargetDensity.OriginalNativeAnalyticChannel.colourNormed,
    P036OriginalTargetDensity.OriginalNativeAnalyticChannel.colourInner,
    P043OutgoingCylinderAtlas.charts] at hDescent ⊢
  dsimp (config := { instances := true }) only [P043OutgoingCylinderAtlas.coverData] at hDescent ⊢
  exact hDescent

#print axioms sourceLinear
#print axioms targetLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward

/-! Every stored local declaration is recursively audited. The exact accepted
monoid descent has the original downTarget function, and its accepted
descendLinear_eq_group theorem identifies it with the original group descent. -/
run_cmd do
  let env := (← Lean.getEnv).setExporting false
  let infos ← env.getLocalConstantInfos (skipTheoremSubDecls := false)
  let names := infos.map (fun ci => ci.name)
  for required in #[``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward.targetLinear] do
    unless names.contains required do
      throwError "Physical-forward audit omitted an original public declaration: {required}"
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut badNames : Array Lean.Name := #[]
  for ci in infos do
    let axs ← Lean.collectAxioms ci.name
    let bad := axs.filter (fun a => !allowed.contains a)
    let record := Lean.Json.mkObj [
      ("declaration", Lean.toJson ci.name.toString),
      ("axioms", Lean.toJson (axs.toList.map Lean.Name.toString)),
      ("forbidden", Lean.toJson (bad.toList.map Lean.Name.toString))]
    IO.println ("P043_PHYSICAL_FORWARD_ALL_LOCAL_AXIOMS " ++ record.compress)
    if !bad.isEmpty then badNames := badNames.push ci.name
  IO.println ("P043_PHYSICAL_FORWARD_ALL_LOCAL_COUNT " ++ toString names.size)
  unless badNames.isEmpty do
    throwError "Physical-forward declarations have forbidden recursive axioms: {badNames}"
  IO.println "P043_PHYSICAL_FORWARD_ALL_LOCAL_AXIOMS_OK"
