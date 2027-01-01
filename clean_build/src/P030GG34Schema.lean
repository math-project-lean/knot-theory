import P030ExactHodgeFieldOperations

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction NativeInvariantSmoothing P026Hodge P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "e" => selectedBasis x d n S hn Q.D7
local notation "B" => (P).D28.native
local notation "R" => (P).D29.tensor.alternating 2
local notation "Family" => NativeCompactCore.RawFamily A
  (fun i => NativeAlternating (A).dimension 2 (F i))

/- Named field types keep the unchanged dependent statements small during
structure projection generation. These are transparent type definitions, not
additional hypotheses or substitute geometric objects. -/

def GG34Field_hodge_exact (hodge : NativeHodgeTwoData A F) :=
  hodge = H

def GG34Field_coefficient_formula (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (z : (A).Model)
    (T : NativeAlternating (A).dimension 2 (F i)),
    actualTwoFormFrameCoefficient (hodge.star i z T) e =
      tensorHodgeCoefficients e (Q.D8.metric.tensor i z) T

def GG34Field_oriented_frame_formula (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (z : (A).Model)
    (f : FourModel ≃L[ℝ] FourModel), 0 < (baseMatrix e f).det →
    ∀ T : NativeAlternating (A).dimension 2 (F i),
    actualTwoFormFrameCoefficient (hodge.star i z T) ((e).map f.toLinearEquiv) =
      tensorHodgeCoefficients ((e).map f.toLinearEquiv) (Q.D8.metric.tensor i z) T

def GG34Field_inverse_metric_jets (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (a b : Fin 4) (m : ℕ),
    ContDiffOn ℝ m
      (fun z => (SourcePositiveMetricGram.metricGram e (Q.D8.metric.tensor i z))⁻¹ a b)
      ((A).domain i)

def GG34Field_density_jets (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (m : ℕ),
    ContDiffOn ℝ m
      (fun z => Real.sqrt (SourcePositiveMetricGram.metricGram e
        (Q.D8.metric.tensor i z)).det) ((A).domain i)

def GG34Field_original_metric (hodge : NativeHodgeTwoData A F) :=
  Q.D8.metric.tensor =
    GG08Reentry1034.selected1034Tensor x d n S hn Q.g Q.D7

def GG34Field_selfdual_fixed (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (z : (A).Model), z ∈ (A).domain i →
    ∀ T : NativeAlternating (A).dimension 2 (F i),
    hodge.star i z (nativeSelfDualProjection A F hodge i z T) =
      nativeSelfDualProjection A F hodge i z T

def GG34Field_antiselfdual_fixed (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (z : (A).Model), z ∈ (A).domain i →
    ∀ T : NativeAlternating (A).dimension 2 (F i),
    hodge.star i z (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T) =
      - originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T

def GG34Field_selfdual_idempotent (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (z : (A).Model), z ∈ (A).domain i →
    ∀ T : NativeAlternating (A).dimension 2 (F i),
    nativeSelfDualProjection A F hodge i z (nativeSelfDualProjection A F hodge i z T) =
      nativeSelfDualProjection A F hodge i z T

def GG34Field_antiselfdual_idempotent (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (z : (A).Model), z ∈ (A).domain i →
    ∀ T : NativeAlternating (A).dimension 2 (F i),
    originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z
      (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T) =
      originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T

def GG34Field_self_after_anti_zero (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (z : (A).Model), z ∈ (A).domain i →
    ∀ T : NativeAlternating (A).dimension 2 (F i),
    nativeSelfDualProjection A F hodge i z
      (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T) = 0

def GG34Field_anti_after_self_zero (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (z : (A).Model), z ∈ (A).domain i →
    ∀ T : NativeAlternating (A).dimension 2 (F i),
    originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z
      (nativeSelfDualProjection A F hodge i z T) = 0

def GG34Field_projector_decomposition (hodge : NativeHodgeTwoData A F) :=
  ∀ (i : (A).Chart) (z : (A).Model)
    (T : NativeAlternating (A).dimension 2 (F i)),
    nativeSelfDualProjection A F hodge i z T +
      originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T = T

/-- Concrete fields of the two frozen GG34 registry clauses (C0306-033).
These are produced laws on the exact original metric and fibre. No caller
supplies the Hodge formula, metric positivity, or a projector law. -/
structure GG34Data where
  coefficient_formula : GG34Field_coefficient_formula x d n S hS hAb anchor hn Q H
  oriented_frame_formula : GG34Field_oriented_frame_formula x d n S hS hAb anchor hn Q H
  inverse_metric_jets : GG34Field_inverse_metric_jets x d n S hS hAb anchor hn Q H
  density_jets : GG34Field_density_jets x d n S hS hAb anchor hn Q H
  original_metric : GG34Field_original_metric x d n S hS hAb anchor hn Q H
  selfdual_fixed : GG34Field_selfdual_fixed x d n S hS hAb anchor hn Q H
  antiselfdual_fixed : GG34Field_antiselfdual_fixed x d n S hS hAb anchor hn Q H
  selfdual_idempotent : GG34Field_selfdual_idempotent x d n S hS hAb anchor hn Q H
  antiselfdual_idempotent : GG34Field_antiselfdual_idempotent x d n S hS hAb anchor hn Q H
  self_after_anti_zero : GG34Field_self_after_anti_zero x d n S hS hAb anchor hn Q H
  anti_after_self_zero : GG34Field_anti_after_self_zero x d n S hS hAb anchor hn Q H
  projector_decomposition : GG34Field_projector_decomposition x d n S hS hAb anchor hn Q H

namespace GG34Data

/-- Definitionally the same original D7/D8 Hodge, with no selectable replacement. -/
def hodge (_D34 : GG34Data x d n S hS hAb anchor hn Q) : NativeHodgeTwoData A F := H

theorem hodge_exact (D34 : GG34Data x d n S hS hAb anchor hn Q) : D34.hodge = H := rfl

end GG34Data

end KnotHolonomy.ContractRevision20261117.SourceForward0306
