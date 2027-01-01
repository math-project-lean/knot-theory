import P046NativeWeight

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
open P038Geometry P038Commutator P046.SymbolFourier I07FirstOrderTransport

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "A" => Q.D7.native
local notation "C" => originalAdjointCoefficient x d n S hS hAb pos anchor hn Q hReduction
local notation "Z" => originalAdjointZeroCoefficient x d n S hS hAb pos anchor hn Q hReduction

open P038.Cutoffs NativeFiniteFourier
open P046.SymbolOperator P038.SignedFourier
local notation "CC" => originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction
local notation "ρ" => P046.CutoffGeometry.highFrequency 4

open Geometry.GG06.Rescue809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalFrame809

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

/-- Exactly the original S.weight witness, pulled through the fixed retained
original tangent gauge. Neither gauge nor weight is selected afresh. -/
def retainedChartWeight (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (z : E4) : ℝ :=
  I07OriginalCoverWeight.weight S hphi p (P026SelectedDerivative.retainedOriginalGauge x d S p bp z)

theorem retained_domain_in_original_source (i : (A).Chart)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (z : E4) (hz : z ∈ (A).domain i) :
    P026SelectedDerivative.retainedOriginalGauge x d S p bp z ∈
      uniformizingSource S.completion n (S.atlas.charts p).chart := by
  change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).domain at hz
  rw [hi] at hz
  exact hz.1.1

theorem retainedChartWeight_smooth (i : (A).Chart)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩))) :
    ContDiffOn ℝ ∞ (retainedChartWeight x d n S hphi p bp) ((A).domain i) :=
  (I07OriginalCoverWeight.weight_contDiffOn S hphi p).comp
    (P026SelectedDerivative.retainedOriginalGauge x d S p bp).contDiff.contDiffOn
    (retained_domain_in_original_source x d n S anchor hn Q i p bp hi)

theorem retainedChartWeight_pos (i : (A).Chart)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (z : E4) (hz : z ∈ (A).domain i) : 0 < retainedChartWeight x d n S hphi p bp z :=
  I07OriginalCoverWeight.weight_pos S hphi p _
    (retained_domain_in_original_source x d n S anchor hn Q i p bp hi z hz)

/-- Literal Raw S.weight at the original regular point, in this actual
selected chart; the full-source extension includes the original axis. -/
theorem retainedChartWeight_original (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (z : E4)
    (hz : P026SelectedDerivative.retainedOriginalGauge x d S p bp z ∈
      OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :
    retainedChartWeight x d n S hphi p bp z =
      S.weight (coverPoint n (S.atlas.charts p).chart
        ⟨P026SelectedDerivative.retainedOriginalGauge x d S p bp z,hz⟩) :=
  I07OriginalCoverWeight.weight_readback S hphi p
    ⟨P026SelectedDerivative.retainedOriginalGauge x d S p bp z,hz⟩

/-- Full b for the original Raw weight on the same selected retained chart. -/
def retainedWeightedB (i : (A).Chart) {K : Set E4} (c : NestedCutoffs A i K)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩))) (s : ℤ) :
    FiniteSymbol 4 12 12 s :=
  weightedBFinite x d n S hS hAb pos anchor hn Q hReduction i c
    (retainedChartWeight x d n S hphi p bp)
    (retainedChartWeight_smooth x d n S anchor hn Q hphi i p bp hi)
    (fun z hz => ne_of_gt (retainedChartWeight_pos x d n S anchor hn Q hphi i p bp hi z hz)) s

/-- The actual E16 producer, S.weight, E17 inverse and E22 symbol enter in
one term, without any new ellipticity, finite bound or C0 hypothesis. -/
def retained_E16_weightedB (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩))) (s : ℤ) :
    FiniteSymbol 4 12 12 s :=
  retainedWeightedB x d n S hS hAb pos anchor hn Q hReduction hphi i
    (originalNestedCutoffs x d n S anchor hn Q i K hK hKU) p bp hi s

theorem retained_original_weighted_composition (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (u : P046.SignedTests.Test 4 12) (z : E4) (hz : z ∈ (A).domain i) :
    originalWeightedAdjoint x d n S hS hAb pos anchor hn Q hReduction i
      (retainedChartWeight x d n S hphi p bp)
      (fun y => coefficientRealPart 12
        (I07FourierCore.OpQ (CC i) c.middle.value ρ (complexifySchwartz 4 12 u) y)) z =
      c.middle.value z • coefficientRealPart 12
        (I07FourierCore.Op (fun _ ξ => (ρ ξ : ℂ) • (1 : I07FourierCore.Mat 12))
          (complexifySchwartz 4 12 u) z) +
      coefficientRealPart 12
        (I07FourierCore.OpB (CC i)
          (weightedComplexZero x d n S hS hAb pos anchor hn Q hReduction i
            (retainedChartWeight x d n S hphi p bp))
          c.middle.value ρ (complexifySchwartz 4 12 u) z) :=
  weighted_middle_real_composition x d n S hS hAb pos anchor hn Q hReduction i c
    (retainedChartWeight x d n S hphi p bp) u z hz
    (((retainedChartWeight_smooth x d n S anchor hn Q hphi i p bp hi).contDiffAt
      ((A).domain_open i |>.mem_nhds hz)).differentiableAt (by simp))
    (ne_of_gt (retainedChartWeight_pos x d n S anchor hn Q hphi i p bp hi z hz))

def retained_E27_term (i : (A).Chart) {K : Set E4} (c : NestedCutoffs A i K)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩))) (s : ℤ)
    (f w : Chart 4 12 s) : Chart 4 12 (s+1) :=
  P046.SymbolOperator.regularizingTerm 4 12 12 s
    (original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s)
    (retainedWeightedB x d n S hS hAb pos anchor hn Q hReduction hphi i c p bp hi s) f w

theorem retained_E24_to_E27_call (i : (A).Chart) {K : Set E4} (c : NestedCutoffs A i K)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩))) (s : ℤ)
    (f w : Chart 4 12 s) (g : P046.SignedTests.Test 4 12) :
    P046.SignedTests.distribution 4 12 (s+1)
      (retained_E27_term x d n S hS hAb pos anchor hn Q hReduction hphi i c p bp hi s f w) g =
      P046.Transpose.realPair 4 12 s (-s) f
        ((original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s).oppositeOperator
          (P046.SignedTests.insertion 4 12 (-s-1) g)) -
      P046.Transpose.realPair 4 12 s (-s) w
        ((retainedWeightedB x d n S hS hAb pos anchor hn Q hReduction hphi i c p bp hi s).oppositeOperator
          (P046.SignedTests.insertion 4 12 (-s-1) g)) :=
  P046.SymbolOperator.E24_to_E27_actual_call 4 12 12 s _ _ f w g

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
