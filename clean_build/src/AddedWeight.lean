import TailEntry
import WeightedMass
import SevenErrors
import TwoEndTests
import ChartGradient
import NaturalLine
import CoreArrow
import CalibratedInverse
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 12288
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 330000

open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P036OriginalTargetDensity P037SameWitness P037OriginalSourceSections

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "A" => w.Q.D7.native
local notation "idx" => w.Q.D7.charts.finite.index
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "enc" i => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i
local notation "full" => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR
local notation "W" => NativePositiveWeights.coreEquiv ((CC).ordered 1).toNativeLinearTransport (CC).weight


private theorem full_selected_read (s : (CC).SourceCore) (i : (A).Chart)
    (z : E4) (hz : z ∈ (A).domain i) (v : Fin 1 → E4) :
    (enc i) (s.val i z v) = (full s).value ((idx) i) z v := by
  have hData := P043RotationCompactDiagonal.data_read
    x d n S hS hAb anchor hn w pos hR s ((idx) i) z v
  have hSelected := P043RotationCompactDiagonal.full_selected_read
    x d n S hS hAb anchor hn w pos hR s i z hz (v 0)
  have hv : (fun _ : Fin 1 => v 0) = v := by
    funext k
    exact congrArg v (Subsingleton.elim 0 k)
  have hSlots := congrArg (fun slots : Fin 1 → E4 => (enc i) (s.val i z slots)) hv
  p053_kernel_application ((hData.trans (hSelected.trans hSlots)).symm) []


private theorem selected_weight (s : (CC).SourceCore) (i : (A).Chart)
    (z : E4) (hz : z ∈ (A).domain i) (v : Fin 1 → E4) :
    (full (W s)).value ((idx) i) z v =
      (CC).weight.val ((ch ((idx) i)).projection z) • (full s).value ((idx) i) z v := by
  let c := (CC).weight.val ((ch ((idx) i)).projection z)
  have hWeightEncode : (enc i) ((W s).val i z v) = c • (enc i) (s.val i z v) := by
    p053_kernel_application (map_smul (enc i) c (s.val i z v)) []
  have hLeft := full_selected_read x d n S hS hAb pos anchor hn w hR hphi mu (W s) i z hz v
  have hRight := full_selected_read x d n S hS hAb pos anchor hn w hR hphi mu s i z hz v
  p053_kernel_application (hLeft.symm.trans
    (hWeightEncode.trans (congrArg (fun b : AdjointModel => c • b) hRight))) []


theorem full_weight (s : (CC).SourceCore) (j : Normalized809Index x d n S)
    (y : E4) (hy : y ∈ (ch j).domain) (v : Fin 1 → E4) :
    (full (W s)).value j y v = (CC).weight.val ((ch j).projection y) • (full s).value j y v := by
  have hCover := P043RotationSelectedSource.sourceDomain_all
    x d n S hn w.Q.D7 w.Q.g w.Q.D5 j y hy
  let i := hCover.choose
  let F := hCover.choose_spec.choose
  have hF : y ∈ F.base.source := hCover.choose_spec.choose_spec
  let z := F.base y
  let u := fun k : Fin 1 => fderiv ℝ F.base y (v k)
  let T := (QF).E F y
  let c := (CC).weight.val ((ch j).projection y)
  have hz : z ∈ (A).domain i := F.target (F.base.map_source hF)
  have hSelected := selected_weight x d n S hS hAb pos anchor hn w hR hphi mu s i z hz u
  have hCovValue := (full s).covariant F y hF v
  have hCovWeighted := (full (W s)).covariant F y hF v
  have hScalar := congrArg (CC).weight.val (F.projection y hF)
  have hScale := congrArg₂ (fun (a : ℝ) (b : AdjointModel) => a • b) hScalar hCovValue
  have hLinear := map_smul T c ((full s).value j y v)
  p053_kernel_application (T.injective
    (hCovWeighted.symm.trans (hSelected.trans (hScale.trans hLinear.symm)))) []

#print axioms full_weight

end Knot036.Added
end
