import K036ExplicitApplication
import FlatActualModelRow036
import BackgroundSeries

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

private def flatRowTestsOfAtlas {σ τ : Type*}
    [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
    (p : Knot036.Excision.Piece σ τ) (a : ModelRow p) (frame : Plane → Frame4)
    (atlas : GaussianAtlas a.U frame a.b a.A a.B) : RowTests p a :=
  ⟨atlas.win.L, atlas.F a.k, atlas.G a.k,
    atlas.tests a.localPair.smoothA a.localPair.smoothB a.k⟩

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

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

local notation "A" => w.Q.D7.native
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => k036_call (Knot036.NativeGraph.plain (CC)) [(BL)]

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "piece" => k036_call (Knot036.NativeGraph.graphPiece (CC)) [(P)]
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "I" => (Label (A) × Fin 12)
local notation "grid" => flat_actual_row x d n S hS hAb pos anchor hn w hR hphi mu

abbrev flat_HeatExpansion := ∀ i : (I), RowTests (piece) ((grid) i)

local notation "Qtest" => flat_HeatExpansion x d n S hS hAb pos anchor hn w hR hphi mu
def flat_compactTrace (q : (Qtest)) (t : ℝ) : ℝ :=
  k036_call (integralTrace (piece) (I)) [(grid), q, t]

theorem flat_closed_formula (q : (Qtest)) :
    (piece).D.IsFredholm ∧ IsCompactOperator (piece).J ∧ Function.Injective (piece).J ∧
    Tendsto (flat_compactTrace x d n S hS hAb pos anchor hn w hR hphi mu q) (𝓝[>] (0:ℝ))
      (𝓝 ((piece).D.index : ℝ)) := by
  let sourceFrame := flat_actual_row_source x d n S hS hAb pos anchor hn w hR hphi mu
  let targetFrame := flat_actual_row_target x d n S hS hAb pos anchor hn w hR hphi mu
  have hd := flat_row_dense x d n S hS hAb pos anchor hn w hR hphi mu
  k036_bind (integral_index (piece) (I)) from_slots
    [(grid), q, hd, sourceFrame.choose, targetFrame.choose,
     sourceFrame.choose_spec, targetFrame.choose_spec]

local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)

local notation "Code" => BackgroundSeries x d n S hS hAb pos anchor hn w hR hphi mu
local notation "Sel" => background_series x d n S hS hAb pos anchor hn w hR hphi mu

def flat_series_expansion (r : ∀ l, (Code) l) : (Qtest) :=
  fun j : (I) =>
    k036_call (flatRowTestsOfAtlas (piece)) [(grid) j, (FrameAt) j.1, r j.1]

def flat_actual_heat : (Qtest) :=
  k036_call (flat_series_expansion x d n S hS hAb pos anchor hn w hR hphi mu) [(Sel)]

def flat_actual_trace : ℝ → ℝ :=
  k036_call (flat_compactTrace x d n S hS hAb pos anchor hn w hR hphi mu)
    [flat_actual_heat x d n S hS hAb pos anchor hn w hR hphi mu]

theorem flat_trace_index :
    (piece).D.IsFredholm ∧ IsCompactOperator (piece).J ∧ Function.Injective (piece).J ∧
    Tendsto (flat_actual_trace x d n S hS hAb pos anchor hn w hR hphi mu) (𝓝[>] (0:ℝ))
      (𝓝 ((piece).D.index : ℝ)) := by
  k036_bind (flat_closed_formula x d n S hS hAb pos anchor hn w hR hphi mu) from_slots
    [flat_actual_heat x d n S hS hAb pos anchor hn w hR hphi mu]

#print axioms flat_HeatExpansion
#print axioms flat_compactTrace
#print axioms flat_closed_formula
#print axioms flat_series_expansion
#print axioms flat_actual_heat
#print axioms flat_actual_trace
#print axioms flat_trace_index

end Knot036.Clear
end
