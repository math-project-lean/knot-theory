import P046WeightedCoefficients
import P046CutoffApplication
import P046FiniteTranspose

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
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

def weightedComplexZero (i : (A).Chart) (φ : E4 → ℝ) (z : E4) : I07FourierCore.Mat 12 :=
  I07FourierCore.complexifyMatrix
    (originalWeightedRealZero x d n S hS hAb pos anchor hn Q hReduction i φ z)

theorem weightedComplexZero_smooth (i : (A).Chart) (φ : E4 → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ ((A).domain i)) (hne : ∀ z ∈ (A).domain i, φ z ≠ 0) :
    ContDiffOn ℝ ∞ (weightedComplexZero x d n S hS hAb pos anchor hn Q hReduction i φ)
      ((A).domain i) :=
  complexifyCLM.contDiff.comp_contDiffOn
    (originalWeightedRealZero_smooth x d n S hS hAb pos anchor hn Q hReduction i φ hφ hne)

def weightedBFinite (i : (A).Chart) {K : Set E4} (c : NestedCutoffs A i K)
    (φ : E4 → ℝ) (hφ : ContDiffOn ℝ ∞ φ ((A).domain i))
    (hne : ∀ z ∈ (A).domain i, φ z ≠ 0) (s : ℤ) : FiniteSymbol 4 12 12 s :=
  original_middle_bFiniteWithZero x d n S hS hAb pos anchor hn Q hReduction i c
    (originalWeightedRealZero x d n S hS hAb pos anchor hn Q hReduction i φ)
    (weightedComplexZero_smooth x d n S hS hAb pos anchor hn Q hReduction i φ hφ hne) s

/-- The b supplied to E22 is exactly the original density/weight-adjusted b,
with the same middle cutoff and E17 inverse as q. -/
theorem weightedBFinite_value (i : (A).Chart) {K : Set E4} (c : NestedCutoffs A i K)
    (φ : E4 → ℝ) (hφ : ContDiffOn ℝ ∞ φ ((A).domain i))
    (hne : ∀ z ∈ (A).domain i, φ z ≠ 0) (s : ℤ) (z ξ : E4) :
    (weightedBFinite x d n S hS hAb pos anchor hn Q hReduction i c φ hφ hne s).value z ξ =
      P046.Composition.action 12 (I07FourierCore.b (CC i)
        (weightedComplexZero x d n S hS hAb pos anchor hn Q hReduction i φ)
        c.middle.value ρ z ξ) := rfl

theorem weighted_middle_complex_composition (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (φ : E4 → ℝ)
    (u : SchwartzMap E4 (EuclideanSpace ℂ (Fin 12))) (z : E4) (hz : z ∈ (A).domain i) :
    P046.Composition.differential (CC i)
      (weightedComplexZero x d n S hS hAb pos anchor hn Q hReduction i φ)
      (I07FourierCore.OpQ (CC i) c.middle.value ρ u) z =
      (c.middle.value z : ℂ) • I07FourierCore.Op
        (fun _ ξ => (ρ ξ : ℂ) • (1 : I07FourierCore.Mat 12)) u z +
      I07FourierCore.OpB (CC i)
        (weightedComplexZero x d n S hS hAb pos anchor hn Q hReduction i φ)
        c.middle.value ρ u z := by
  apply P046.CompositionSymbolRegularity.original_q_composition (CC i) c.middle.value
    ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset
  · exact originalComplexLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i
  · intro y hy ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i y hy ξ hξ)
  · exact hz

theorem weighted_middle_real_composition (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (φ : E4 → ℝ)
    (u : SchwartzMap E4 (EuclideanSpace ℝ (Fin 12))) (z : E4) (hz : z ∈ (A).domain i)
    (hφ : DifferentiableAt ℝ φ z) (hne : φ z ≠ 0) :
    originalWeightedAdjoint x d n S hS hAb pos anchor hn Q hReduction i φ
      (fun y => coefficientRealPart 12
        (I07FourierCore.OpQ (CC i) c.middle.value ρ (complexifySchwartz 4 12 u) y)) z =
      c.middle.value z • coefficientRealPart 12
        (I07FourierCore.Op (fun _ ξ => (ρ ξ : ℂ) • (1 : I07FourierCore.Mat 12))
          (complexifySchwartz 4 12 u) z) +
      coefficientRealPart 12
        (I07FourierCore.OpB (CC i)
          (weightedComplexZero x d n S hS hAb pos anchor hn Q hReduction i φ)
          c.middle.value ρ (complexifySchwartz 4 12 u) z) := by
  let v := I07FourierCore.OpQ (CC i) c.middle.value ρ (complexifySchwartz 4 12 u)
  have hv := original_middle_OpQ_differentiable x d n S hS hAb pos anchor hn Q hReduction
    i c (complexifySchwartz 4 12 u) z
  have hreal := P046.Composition.differential_realPart
    (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i)
    (originalWeightedRealZero x d n S hS hAb pos anchor hn Q hReduction i φ) v z hv
  have hphys := originalWeightedAdjoint_coefficients x d n S hS hAb pos anchor hn Q hReduction
    i φ (fun y => coefficientRealPart 12 (v y)) z hz hφ hne
      ((coefficientRealPart 12).differentiableAt.comp z hv)
  have hcomp := weighted_middle_complex_composition x d n S hS hAb pos anchor hn Q hReduction
    i c φ (complexifySchwartz 4 12 u) z hz
  rw [hphys, ← hreal]
  change coefficientRealPart 12 (P046.Composition.differential (CC i)
    (weightedComplexZero x d n S hS hAb pos anchor hn Q hReduction i φ) v z) = _
  rw [hcomp,map_add]
  congr 1
  exact P046.Composition.realPart_ofReal_smul 12 _ _

/-- E22 at the actual rank12 source/target, on original real tests. -/
theorem q_E22_original_distribution (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (f g : P046.SignedTests.Test 4 12) :
    P046.SignedTests.distribution 4 12 (s+1)
      ((original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s).operator
        (P046.SignedTests.insertion 4 12 s f)) g =
      (∫ z, inner ℂ (I07FourierCore.OpQ (CC i) c.middle.value ρ (complexTest 4 12 f) z)
        (complexTest 4 12 g z)).re :=
  (original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s).operator_distribution_I07 _ rfl f g

theorem weighted_b_E22_original_distribution (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (φ : E4 → ℝ) (hφ : ContDiffOn ℝ ∞ φ ((A).domain i))
    (hne : ∀ z ∈ (A).domain i, φ z ≠ 0) (s : ℤ) (f g : P046.SignedTests.Test 4 12) :
    P046.SignedTests.distribution 4 12 (s+1)
      ((weightedBFinite x d n S hS hAb pos anchor hn Q hReduction i c φ hφ hne s).operator
        (P046.SignedTests.insertion 4 12 s f)) g =
      (∫ z, inner ℂ (I07FourierCore.OpB (CC i)
        (weightedComplexZero x d n S hS hAb pos anchor hn Q hReduction i φ)
        c.middle.value ρ (complexTest 4 12 f) z) (complexTest 4 12 g z)).re :=
  (weightedBFinite x d n S hS hAb pos anchor hn Q hReduction i c φ hφ hne s).operator_distribution_I07 _ rfl f g

/-- The actual E23/E24 incoming E27 term uses these same q and weighted b. -/
def weightedE27Term (i : (A).Chart) {K : Set E4} (c : NestedCutoffs A i K)
    (φ : E4 → ℝ) (hφ : ContDiffOn ℝ ∞ φ ((A).domain i))
    (hne : ∀ z ∈ (A).domain i, φ z ≠ 0) (s : ℤ)
    (f w : Chart 4 12 s) : Chart 4 12 (s+1) :=
  P046.SymbolOperator.regularizingTerm 4 12 12 s
    (original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s)
    (weightedBFinite x d n S hS hAb pos anchor hn Q hReduction i c φ hφ hne s) f w

theorem weighted_E24_to_E27_call (i : (A).Chart) {K : Set E4} (c : NestedCutoffs A i K)
    (φ : E4 → ℝ) (hφ : ContDiffOn ℝ ∞ φ ((A).domain i))
    (hne : ∀ z ∈ (A).domain i, φ z ≠ 0) (s : ℤ)
    (f w : Chart 4 12 s) (g : P046.SignedTests.Test 4 12) :
    P046.SignedTests.distribution 4 12 (s+1)
      (weightedE27Term x d n S hS hAb pos anchor hn Q hReduction i c φ hφ hne s f w) g =
      P046.Transpose.realPair 4 12 s (-s) f
        ((original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s).oppositeOperator (P046.SignedTests.insertion 4 12 (-s-1) g)) -
      P046.Transpose.realPair 4 12 s (-s) w
        ((weightedBFinite x d n S hS hAb pos anchor hn Q hReduction i c φ hφ hne s).oppositeOperator (P046.SignedTests.insertion 4 12 (-s-1) g)) :=
  P046.SymbolOperator.E24_to_E27_actual_call 4 12 12 s _ _ f w g

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
