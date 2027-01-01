import P053OriginalGlobalForms
import P053NativeChartMeasure
import GeometryPhysicalMeasure

/-! The ONE closed theta uses the exact original I13 source and genuine
target paired carriers, with Q.mu and the late-reduction selected original
connection. These are literal bindings of the fixed original producers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 100
open Set Function MeasureTheory Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeExteriorCompletion NativePositiveWeights NativePhysicalWeakAction

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29ClosedMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext GG28Construction P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
scoped instance originalTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
scoped instance originalT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
scoped instance originalMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
scoped instance originalBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "B" => (P).D28.native
local notation "R1" => (P).D29.tensor.ordered 1
local notation "R0" => (P).D29.tensor.ordered 0
local notation "Ra" => (P).D29.tensor.alternating 2
local notation "R2" => (P).D29.tensor.ordered 2
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q
local notation "hC" => Analytic.W04.originalConnection_smooth x d n S hS hAb anchor hn Q
local notation "hΓ" => Analytic.W04.originalLC_smooth x d n S hS hAb anchor hn Q


local notation "hCov" => P053OriginalGlobal.originalFirstArrow x d n S hS hAb pos anchor hn Q hReduction
local notation "FS" => P053OriginalGlobal.sourceForm x d n S hS hAb pos anchor hn Q hReduction
local notation "FT" => P053OriginalGlobal.targetForm x d n S hS hAb pos anchor hn Q hReduction


/-- The original Q.mu chart law, with exactly one native isotropy divisor. -/
theorem original_chart_measure (i : Q.D7.native.Chart) :
    Measure.map (Q.D7.native.projection i)
      (P053.NativeChartMeasure.coordinateMeasure Q.D7.native i
        (fun z => (Q.D7.native.order i : ℝ)⁻¹ * I06956.metricDensity Q.D8.metric i z)) =
      Q.mu.restrict (Q.D7.native.projection i '' Q.D7.native.domain i) := by
  exact P038Geometry.originalFullChart_measure x d n S anchor hn Q i

/-- Original compactness of the whole two-cap theta, not a new analytic input. -/
theorem original_closed_compact : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001.actualTwoCapAttachment_compactSpace x d S.completion

#print axioms original_chart_measure
#print axioms original_closed_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29ClosedMeasure
