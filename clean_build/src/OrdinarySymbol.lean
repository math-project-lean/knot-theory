import K036ExplicitApplication
import OriginalProjection
import CapClosedIntegral
import K036IncomingRetainedRegular
import K036AtlasHomAlgebra
import OutgoingBackEnergy
import OrdinaryProjected
import IncomingBackEnergy
import OriginalDiagonal
import K036GapAlgebra
import K036SelectedOutgoingFields
import OrdinarySlots
import K036SelectedIncomingFields
import K036CylinderAlgebra
import PhysicalEscapes
import AddedRaw
import PhysicalUpper
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 12288
set_option maxHeartbeats 4730000
set_option synthInstance.maxHeartbeats 300000

open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG41Original GG28Construction P026Connection P026Ordinary
open NativeFiniteJets P043NativeTensorAlgebra

open P030ExactHodge Knot036.Atlas

-- Resolve the source and target instances while the channel is abstract.
universe u v
private abbrev ordinaryDifference (D : P036OriginalTargetDensity.OriginalNativeAnalyticChannel.{u,v})
    (laws : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (source : D.SourceCore) (target : D.TargetCore) : D.TargetCore :=
  Knot036.Atlas.runLinear (P053N12OriginalChannelDifferential.nativeCore D laws) source - target

private theorem ordinaryNear (z : E4) {domain : Set E4} (h : domain ∈ 𝓝 z)
    {pred : E4 → Prop} (pointwise : ∀ y ∈ domain, pred y) : ∀ᶠ y in 𝓝 z, pred y := by
  filter_upwards [h] with y hy
  exact pointwise y hy

private theorem ordinaryEverywhere (z : E4) {pred : E4 → Prop}
    (pointwise : ∀ y, pred y) : ∀ᶠ y in 𝓝 z, pred y :=
  Filter.Eventually.of_forall pointwise

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j:arg => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j:arg => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j:arg => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))


variable
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
open KnotHolonomy.P043OriginalWeight KnotHolonomy.P036OriginalDifferentialPhysical
open KnotHolonomy.P036OriginalDifferentialCore P043RotationPhysicalCutoff
open Knot036.Cutoff

variable (s : OriginalCore S 1 R1)
  (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
local notation "j₀" => (.inr ⟨q, a⟩ : P026NoncapBundle.Index x d n S)
local notation "j" => (.inr (.inr (j₀)) : Normalized809Index x d n S)
local notation "i₀" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "U" => (D7 j).native.domain (i₀)
local notation "π" => (D7 j).native.projection (i₀)
local notation "rawAt" R:arg t:arg =>
  k036_call (P043GlobalNoncapMultiplier.raw x d n S hS hAb anchor hn (D7 j) R) [t, (i₀), (j₀)]
local notation "P" => ordinaryPoint x d S q a
local notation "w₀" => originalBaseWeight S hphi
local notation "op" => operatorCore S hS R0 R1 R2 Ra (w₀)
local notation "ord" => NativeTargetJets.alternatingCoreToOrdered Ra R2
local notation "W" => weightedInput S R1 (w₀)
local notation "α" => Analytic.A07.targetCore S hS R0 Ra
local notation "E₀" => P043OriginalEnergyReadback.energy S hS R1 0
local notation "f" => fC x d n S hn anchor w.B

open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
local notation "F" => P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1
local notation "F₀" => P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR R0 Ra R2
variable (mu : Bool → ℝ)
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR

theorem ordinary_symbol
    (BL : NativeAdjointLaws (CC).atlas (CC).atlasLaws (CC).colour (CC).adjoint)
    (z : E4) (hz : z ∈ U) :
    let t := k036_call (runLinear (op)) [s]
    k036_call (SymbolAt (CC))
      [k036_call (ordinaryDifference (CC)) [BL, F s, F₀ t.1 t.2],
       f, π z, E₀ s (P z).val] := by
  let t : α := k036_call (runLinear (op)) [s]
  let r := F s
  let t' := F₀ t.1 t.2
  let u := rawAt R1 s
  let b := rawAt R1 (k036_call (W) [s])
  let c := fun y => (w₀).val (P y).val
  let v₀ := (rawAt R0 t.1) z
  let v₂ := (rawAt R2 (ord t.2.val)) z
  let mass := E₀ s (P z).val
  have hpos : ∀ p, 0 ≤ f p := fun p => (Knot036.Quadrant.closed x d n S hn anchor w.B p).1.1
  have hf := P043CompactCutoffCovariantBounds.paired_f_smooth x d n S hn anchor w
  have hc : 0 < c z := (w₀).pos _
  have hU := ((D7 j).native.domain_open (i₀)).mem_nhds hz
  have hi : (D7 j).charts.finite.index (i₀) = j := rfl
  have hsm := k036_call (P043GlobalNoncapMultiplier.raw_smooth x d n S hS hAb anchor hn (D7 j) R1)
    [k036_call (W) [s], (i₀), (j₀), hi]
  have hb := (hsm.differentiableOn (by simp)).differentiableAt hU
  have ha := ordinaryEverywhere z
    (k036_call (ordinary_scaled x d n S hS hAb anchor hn w R1 hphi) [s, q, a])
  have hw := ordinaryNear z hU fun y hy =>
    k036_call (ordinary_weight x d n S hS hAb pos anchor hn w hR hphi mu) [q, a, y, hy]
  have he := ordinaryNear z hU fun y hy =>
    k036_call (ordinary_input x d n S hS hAb pos anchor hn w hR R1) [s, q, a, y, hy]
  have ht := k036_call (ordinary_output x d n S hS hAb pos anchor hn w hR R0 Ra R2) [q, a, t, z, hz]
  have hp := k036_call (ordinary_projection x d n S hS hAb pos anchor hn w hR R1 R0 Ra R2 hphi) [s, q, a, z, hz]
  have hm := k036_call (ordinary_value x d n S hS hAb pos anchor hn w hR R1) [s, q, a, z, hz]
  k036_bind (raw_symbol x d n S hS hAb pos anchor hn w hR hphi mu)
    from_slots [BL,r,t',f,mass,hf,hpos,j,z,hz,u,b,c,hc,hw,hb,ha,he,v₀,v₂,ht,hp,hm]

#print axioms ordinary_symbol
end Knot036.Added
end
