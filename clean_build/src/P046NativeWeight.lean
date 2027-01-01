import P046WeightedOperators
import I13OriginalWeightReadback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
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

open NativePositiveWeights

/-- The literal original native weight pulled back by this same Q.D7 chart.
It is the existing BaseWeight input, not a new positive scalar choice. -/
def nativeChartWeight (w : BaseWeight (A)) (i : (A).Chart) (z : E4) : ℝ :=
  w.val ((A).projection i z)

theorem nativeChartWeight_smooth (w : BaseWeight (A)) (i : (A).Chart) :
    ContDiffOn ℝ ∞ (nativeChartWeight x d n S anchor hn Q w i) ((A).domain i) :=
  w.smooth i

theorem nativeChartWeight_pos (w : BaseWeight (A)) (i : (A).Chart) (z : E4) :
    0 < nativeChartWeight x d n S anchor hn Q w i z := w.pos _

def nativeWeightedB (w : BaseWeight (A)) (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) : FiniteSymbol 4 12 12 s :=
  weightedBFinite x d n S hS hAb pos anchor hn Q hReduction i c
    (nativeChartWeight x d n S anchor hn Q w i)
    (nativeChartWeight_smooth x d n S anchor hn Q w i)
    (fun z _ => ne_of_gt (nativeChartWeight_pos x d n S anchor hn Q w i z)) s

/-- The literal E16 producer is consumed with its same actual compact stage. -/
def native_E16_weightedB (w : BaseWeight (A)) (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (s : ℤ) : FiniteSymbol 4 12 12 s :=
  nativeWeightedB x d n S hS hAb pos anchor hn Q hReduction w i
    (originalNestedCutoffs x d n S anchor hn Q i K hK hKU) s

theorem native_weighted_composition (w : BaseWeight (A)) (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (u : P046.SignedTests.Test 4 12) (z : E4) (hz : z ∈ (A).domain i) :
    originalWeightedAdjoint x d n S hS hAb pos anchor hn Q hReduction i
      (nativeChartWeight x d n S anchor hn Q w i)
      (fun y => coefficientRealPart 12
        (I07FourierCore.OpQ (CC i) c.middle.value ρ (complexifySchwartz 4 12 u) y)) z =
      c.middle.value z • coefficientRealPart 12
        (I07FourierCore.Op (fun _ ξ => (ρ ξ : ℂ) • (1 : I07FourierCore.Mat 12))
          (complexifySchwartz 4 12 u) z) +
      coefficientRealPart 12
        (I07FourierCore.OpB (CC i)
          (weightedComplexZero x d n S hS hAb pos anchor hn Q hReduction i
            (nativeChartWeight x d n S anchor hn Q w i))
          c.middle.value ρ (complexifySchwartz 4 12 u) z) :=
  weighted_middle_real_composition x d n S hS hAb pos anchor hn Q hReduction i c
    (nativeChartWeight x d n S anchor hn Q w i) u z hz
    (((nativeChartWeight_smooth x d n S anchor hn Q w i).contDiffAt
      ((A).domain_open i |>.mem_nhds hz)).differentiableAt (by simp))
    (ne_of_gt (nativeChartWeight_pos x d n S anchor hn Q w i z))

def native_E27_term (w : BaseWeight (A)) (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (f u : Chart 4 12 s) : Chart 4 12 (s+1) :=
  P046.SymbolOperator.regularizingTerm 4 12 12 s
    (original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s)
    (nativeWeightedB x d n S hS hAb pos anchor hn Q hReduction w i c s) f u

/-- Same-input E24 to the frozen original E27 port, at the genuine chart and
rank, with the actual full density/weight C0. -/
theorem native_E24_to_E27_call (w : BaseWeight (A)) (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (f u : Chart 4 12 s)
    (g : P046.SignedTests.Test 4 12) :
    P046.SignedTests.distribution 4 12 (s+1)
      (native_E27_term x d n S hS hAb pos anchor hn Q hReduction w i c s f u) g =
      P046.Transpose.realPair 4 12 s (-s) f
        ((original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s).oppositeOperator
          (P046.SignedTests.insertion 4 12 (-s-1) g)) -
      P046.Transpose.realPair 4 12 s (-s) u
        ((nativeWeightedB x d n S hS hAb pos anchor hn Q hReduction w i c s).oppositeOperator
          (P046.SignedTests.insertion 4 12 (-s-1) g)) :=
  P046.SymbolOperator.E24_to_E27_actual_call 4 12 12 s _ _ f u g

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
