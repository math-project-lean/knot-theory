import K036ExplicitApplication
import FlatDualColumn036
import FlatDeckIdentity036
import ClosedFormula
import TangentZeros036
import ConeSlope036
import TangentLocal036
import FlatActualLocalPair036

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
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q


open NativeFiniteJets NativeInvariantSmoothing
local notation "g" => w.Q.D8.metric
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => k036_call (Knot036.NativeGraph.plain (CC)) [(BL)]
local notation "rs" => flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
local notation "src" => flat_srcPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "tgt" => flat_tgtPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "piece" => k036_call (Knot036.NativeGraph.graphPiece (CC)) [(P)]
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "I" => (Label (A) × Fin 12)
local notation "SDread" => flat_srcAverage x d n S hS hAb pos anchor hn w hR
local notation "TDread" => flat_tgtAverage x d n S hS hAb pos anchor hn w hR
local notation "del" => chartConnection x d n S hS hAb pos anchor hn w hR
local notation "realRow" => Chart.actual_row x d n S hS hAb pos anchor hn w hR hphi mu

def flat_actual_row (j : (I)) : ModelRow (piece) :=
  let i := patch (A) j.1
  let r := (realRow) (j.1,0)
  let a := r.A
  let b := eraseColour r.A r.B ((del) i)
  k036_call (@ModelRow.mk _ _ _ _ _ _ (piece))
    [(A).domain i, factor (A) j.1, j.2, a, b,
     (src) i, (tgt) i, (rs) i, (rt) i, (SDread) i, (TDread) i,
     flat_local_model x d n S hS hAb pos anchor hn w hR hphi mu j.1,
     flat_src_observation x d n S hS hAb pos anchor hn w hR hphi mu i,
     flat_tgt_observation x d n S hS hAb pos anchor hn w hR hphi mu i]

local notation "a" => flat_actual_row x d n S hS hAb pos anchor hn w hR hphi mu


theorem flat_actual_row_op (j : (I)) (f : Plane → Fibre)
    (hf : ContDiffOn ℝ ∞ f ((a) j).U) (z : Plane) (hz : z ∈ ((a) j).U) :
    (L) (patch (A) j.1) f z = operate ((a) j).A ((a) j).B f z := by
  let r := (realRow) (j.1,0)
  have h₀ := Chart.actual_row_op x d n S hS hAb pos anchor hn w hR hphi mu (j.1,0)
  k036_bind (flat_chart_match x d n S hS hAb pos anchor hn w hR (patch (A) j.1) r.A r.B)
    from_slots [h₀,z,hz,f,hf]

theorem flat_row_dense : DenseRange (fun p => (piece).J ((piece).src p)) := by
  k036_done sourceInsertion_denseRange (CC) 0


local notation "ν" => (Measure.count : Measure (I)).prod (volume : Measure Plane)
theorem flat_actual_row_source :
    ∃ j : (piece).H →ₗᵢ[ℝ] Lp ℝ 2 (ν), ∀ p,
      (fun q => j ((piece).J ((piece).src p)) q) =ᵐ[ν]
        (fun q => rowRead ((a) q.1).f ((a) q.1).b ((a) q.1).k p q.2) := by
  k036_done flat_source_frame x d n S hS hAb pos anchor hn w hR hphi mu

theorem flat_actual_row_target :
    ∃ j : (piece).Y →ₗᵢ[ℝ] Lp ℝ 2 (ν), ∀ p,
      (fun q => j ((piece).tgt p) q) =ᵐ[ν]
        (fun q => rowRead ((a) q.1).g ((a) q.1).b ((a) q.1).k p q.2) := by
  k036_done flat_target_frame x d n S hS hAb pos anchor hn w hR hphi mu

#print axioms flat_actual_row
#print axioms flat_actual_row_op
#print axioms flat_row_dense
#print axioms flat_actual_row_source
#print axioms flat_actual_row_target
end Knot036.Clear
end
