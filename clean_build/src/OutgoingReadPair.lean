import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import K036IncomingMassChart
import MatchedCapCharts
import OutgoingMass
import RetainedMassProduct
import AddedCapsRead
import PhysicalControls
import LeftBackEnergy
import RetainedBackEnergy
import OutgoingRetainedCross
import ReverseCapBound
import RankTurn
import TwinSquare
import CylinderTargetInverse
import OutgoingField
import OriginalPhysicalSquare
import RightBackEnergy
import CapTangentSquare
import CapClosedSquare
import ClosedCoreDiagonal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 9800

open Set Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809 Geometry.GG26CanonicalFibre Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P036OriginalTargetDensity P037SameWitness P037OriginalFlat
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "G" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "G₀" => P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR D26
  (rate false) (-rate false) (rate true) (-rate true)
local notation "Obs" => Knot036.SelectedOutput.observation x d n S hS hAb anchor hn w pos hR
local notation "full" => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "frame" => initialFrame S hS hAb anchor
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "newC" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "I" => P043OutgoingPhysical.ChartIndex x d n hn S anchor w.B hS
local notation "φ[" q "," j "]" => P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j
local notation "U[" q "," j "]" => P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j


theorem outgoing_pair (ti : (Cap false).TargetCore) (tO : (Cap true).TargetCore)
    (q : actual962FullPiece x d n) (i : I) (z : E4)
    (hz : z ∈ U[q,i.1]) (hi : φ[q,i.1] z ∈ (newC i).target) (v : Fin 2 → E4) :
    Obs (runLinear G₀ (ti,tO)) (.inl q) z v =
      g ((ch (.inl q)).projection z) •
        ((frame).symm (tO.1.val i (φ[q,i.1] z) Fin.elim0),
          (frame).symm (tO.2.val.val i (φ[q,i.1] z) (fun k => fderiv ℝ φ[q,i.1] z (v k)))) := by
  letI := CS
  let y := φ[q,i.1] z
  let u : Fin 2 → E4 := fun k => fderiv ℝ φ[q,i.1] z (v k)
  let t₂ := P043NativeEnergyIntegration.targetTwo (Cap true) tO.2
  have hSample := Knot036.SelectedOutput.caps_sampleO x d n S hS hAb anchor hn w pos hR D26
    (rate false) (-rate false) (rate true) (-rate true) ti tO q z hz.1 v
  have hScalar := outgoing_field x d n hn S hS hAb anchor w D26 q i z hz hi 0 tO.1 Fin.elim0
  have hTwo := outgoing_field x d n hn S hS hAb anchor w D26 q i z hz hi 2 t₂ v
  have hEmpty : (fun k : Fin 0 => fderiv ℝ φ[q,i.1] z (Fin.elim0 k)) =
      (Fin.elim0 : Fin 0 → E4) := Subsingleton.elim _ _
  have h₀ := hScalar.trans (congrArg (fun vv : Fin 0 → E4 => tO.1.val i y vv) hEmpty)
  have hOrdered : t₂.val i y u = tO.2.val.val i y u := by
    first
    | rfl
    | have hDomain : y ∈ (Cap true).atlas.domain i := hi
      simp [t₂, P043NativeEnergyIntegration.targetTwo, NativeTargetJets.alternatingCoreToOrdered, hDomain]
  have h₂ := hTwo.trans hOrdered
  have hPair : Knot036.SelectedOutput.sampleO x d n S hS hAb anchor hn w D26
      (rate true) (-rate true) tO q z v =
      ((frame).symm (tO.1.val i y Fin.elim0), (frame).symm (tO.2.val.val i y u)) := by
    apply Prod.ext
    · k036_done congrArg ((frame).symm) h₀
    · k036_done congrArg ((frame).symm) h₂
  have hScale := congrArg (fun a : AdjointModel × AdjointModel => g ((ch (.inl q)).projection z) • a) hPair
  k036_done hSample.trans hScale


include hphi in
theorem outgoing_source (si : (Cap false).SourceCore) (so : (Cap true).SourceCore)
    (q : actual962FullPiece x d n) (i : I) (z : E4)
    (hz : z ∈ U[q,i.1]) (hi : φ[q,i.1] z ∈ (newC i).target) (v : Fin 1 → E4) :
    (full (runLinear G (si,so))).value (.inl q) z v =
      g ((ch (.inl q)).projection z) •
        (frame).symm (so.val i (φ[q,i.1] z) (fun k => fderiv ℝ φ[q,i.1] z (v k))) := by
  letI := CS
  have hFull := full_caps_outgoing x d n hn S hS hAb pos anchor w hR D26 hphi si so q z hz.1 v
  have hField := outgoing_field x d n hn S hS hAb anchor w D26 q i z hz hi 1 so v
  have hScale := congrArg (fun a => g ((ch (.inl q)).projection z) • (frame).symm a) hField
  exact hFull.trans hScale

#print axioms outgoing_pair
#print axioms outgoing_source
end Knot036.Added

