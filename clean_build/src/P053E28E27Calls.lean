import P053E28ActualWeights
import P046OriginalWeightReadback
import P053RD02ActualCoefficients

/-! Named calls from the two unchanged original product-end families to
the same E27 local gain.  The weak graph is written with the literal
outward-rho conjugated zero matrix.  Its proven equality with the raw
clock's +delta matrix supplies the existing stationary finite profiles.
The common constants below are computed from those finite profiles. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff BigOperators Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28E27Calls
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative P037OrientedCharts
open P037OriginalProduct P053E28ProductFrames P053E28ProductCutoffs P053E28ProductEllipticity
open P053E28Weighted P053E28ActualWeights P038.SignedFourier

open P053E28ProductUniform
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local notation "inA" => P037ProductOriented.incomingCylinderAtlas
local notation "outA" => P037ProductOriented.outgoingCylinderAtlas x d n hn

theorem incoming_original_zero_smooth (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) :
    ContDiffOn ℝ ∞ (incomingOutwardZero x d n hn S hS hAb anchor δ ia a)
      ((inA).domain ((ia.1,a),ia.2)) := by
  rw [incoming_outward_zero_eq]
  exact incoming_weighted_zero_smooth x d n hn S hS hAb anchor δ ia a

theorem outgoing_original_zero_smooth (δ : ℝ)
    (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    ContDiffOn ℝ ∞ (outgoingOutwardZero x d n hn S hS hAb anchor B δ ia a)
      ((outA).domain ((ia.1,a),ia.2)) := by
  rw [outgoing_outward_zero_eq]
  exact outgoing_weighted_zero_smooth x d n hn S hS hAb anchor B δ ia a

/-- Zero weight recovers the literal original unweighted differential
matrix, so the same named calls also retain that original case. -/
theorem incoming_unweighted_zero (ia : IncomingChartIndex × Bool) (a : ℝ) :
    incomingOutwardZero x d n hn S hS hAb anchor 0 ia a =
      incomingRealZero x d n hn S hS hAb anchor ia a := by
  funext z
  rw [incoming_outward_zero_eq,incoming_weighted_zero_expanded]
  simp only [zero_mul,zero_smul,Finset.sum_const_zero,sub_zero]

theorem outgoing_unweighted_zero (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    outgoingOutwardZero x d n hn S hS hAb anchor B 0 ia a =
      outgoingRealZero x d n hn S hS hAb anchor B ia a := by
  funext z
  rw [outgoing_outward_zero_eq,outgoing_weighted_zero_expanded]
  simp only [zero_mul,zero_smul,Finset.sum_const_zero,sub_zero]

section Incoming
variable (δ : ℝ) (s : ℤ)
local notation "IIndex" => ((IncomingChartIndex × IncomingChartIndex) × Bool) × ℤ
local notation "chart" => incomingProfileChart 
local notation "sets" => incomingProfileSets 
local notation "cuts" => incomingProfileCuts n hn
local notation "leading" => incomingProfileLeading x d n hn S hS hAb anchor
local notation "leadingSmooth" => incomingProfileLeadingSmooth x d n hn S hS hAb anchor
local notation "inverse" => incomingProfileInverse x d n hn S hS hAb anchor
local notation "zeroMatrix" => incomingWeightedProfileZero x d n hn S hS hAb anchor δ
local notation "zeroSmooth" => incomingWeightedProfileSmooth x d n hn S hS hAb anchor δ
local notation "originalZero" => (fun j : IIndex => incomingOutwardZero
  x d n hn S hS hAb anchor δ (j.1.1.1,j.1.2) (-(j.2 : ℝ)))
local notation "originalZeroSmooth" => (fun j : IIndex => incoming_original_zero_smooth
  x d n hn S hS hAb anchor δ (j.1.1.1,j.1.2) (-(j.2 : ℝ)))
local notation "profiles" => incomingWeightedProfiles x d n hn S hS hAb anchor δ s

def incomingGainConstant : ℝ :=
  P053.E27Uniform.uniformConstant (A := inA) chart sets cuts leading leadingSmooth inverse
    zeroMatrix zeroSmooth s profiles

theorem incoming_gain_constant_nonnegative :
    0 ≤ incomingGainConstant x d n hn S hS hAb anchor δ s :=
  P053.E27Uniform.uniformConstant_nonnegative (A := inA) chart sets cuts leading leadingSmooth
    inverse zeroMatrix zeroSmooth s profiles

def incomingGain (j : IIndex) (u Pu : Chart 4 12 s) : Chart 4 12 (s+1) :=
  P053.E27.localizedValue (A := inA) (cuts j) (leading j) (leadingSmooth j) (inverse j)
    (zeroMatrix j) (zeroSmooth j) s u Pu

theorem incoming_gain_same_E27 (j : IIndex) (u Pu : Chart 4 12 s) :
    incomingGain x d n hn S hS hAb anchor δ s j u Pu =
      P053.E27.localizedValue (A := inA) (cuts j) (leading j) (leadingSmooth j) (inverse j)
        (zeroMatrix j) (zeroSmooth j) s u Pu := rfl

theorem incoming_gain_distribution (j : IIndex) (u Pu : Chart 4 12 s)
    (hgraph : P053.E27.OriginalGraph (A := inA) (cuts j) (leading j) (leadingSmooth j)
      (originalZero j) (originalZeroSmooth j) s u Pu)
    (g : P046.SignedTests.Test 4 12) :
    P046.SignedTests.distribution 4 12 (s+1)
      (incomingGain x d n hn S hS hAb anchor δ s j u Pu) g =
        P046.SignedTests.distribution 4 12 s ((cuts j).inner.signedMultiplier 12 s u) g := by
  have hw : P053.E27.OriginalGraph (A := inA) (cuts j) (leading j) (leadingSmooth j)
      (zeroMatrix j) (zeroSmooth j) s u Pu := by
    simpa only [incoming_outward_zero_eq,incomingWeightedProfileZero] using hgraph
  exact P053.E27.localizedValue_distribution (A := inA) (cuts j) (leading j)
    (leadingSmooth j) (inverse j) (zeroMatrix j) (zeroSmooth j) s u Pu hw g

theorem incoming_gain_bound (j : IIndex) (u Pu : Chart 4 12 s) :
    ‖incomingGain x d n hn S hS hAb anchor δ s j u Pu‖ ≤
      incomingGainConstant x d n hn S hS hAb anchor δ s * (‖Pu‖+‖u‖) :=
  P053.E27Uniform.actual_value_uniform (A := inA) chart sets cuts leading leadingSmooth inverse
    zeroMatrix zeroSmooth s profiles j u Pu

/-- Actual incoming E28 data invoke the same E27 value with a constant
independent of the integer chart translate.  The graph is the literal
outward-conjugated graph, with the original sign and clock offset. -/
theorem incoming_original_E27_call (j : IIndex) (u Pu : Chart 4 12 s)
    (hgraph : P053.E27.OriginalGraph (A := inA) (cuts j) (leading j) (leadingSmooth j)
      (originalZero j) (originalZeroSmooth j) s u Pu) :
    ∃ v : Chart 4 12 (s+1),
      v = P053.E27.localizedValue (A := inA) (cuts j) (leading j) (leadingSmooth j) (inverse j)
        (zeroMatrix j) (zeroSmooth j) s u Pu ∧
      (∀ g : P046.SignedTests.Test 4 12, P046.SignedTests.distribution 4 12 (s+1) v g =
        P046.SignedTests.distribution 4 12 s ((cuts j).inner.signedMultiplier 12 s u) g) ∧
      ‖v‖ ≤ incomingGainConstant x d n hn S hS hAb anchor δ s * (‖Pu‖+‖u‖) :=
  ⟨incomingGain x d n hn S hS hAb anchor δ s j u Pu,rfl,
    incoming_gain_distribution x d n hn S hS hAb anchor δ s j u Pu hgraph,
    incoming_gain_bound x d n hn S hS hAb anchor δ s j u Pu⟩

def incomingFamily (u Pu : P053.E27Family.Charts (A := inA) (ι := IIndex) (r := 12) s) :
    P053.E27Family.Charts (A := inA) (ι := IIndex) (r := 12) (s+1) :=
  P053.E27Uniform.family (A := inA) chart sets cuts leading leadingSmooth inverse
    zeroMatrix zeroSmooth s profiles u Pu

theorem incoming_family_E27_call
    (u Pu : P053.E27Family.Charts (A := inA) (ι := IIndex) (r := 12) s)
    (hgraph : ∀ j, P053.E27.OriginalGraph (A := inA) (cuts j) (leading j) (leadingSmooth j)
      (originalZero j) (originalZeroSmooth j) s (u j) (Pu j)) :
    (∀ j, incomingFamily x d n hn S hS hAb anchor δ s u Pu j =
      P053.E27.localizedValue (A := inA) (cuts j) (leading j) (leadingSmooth j) (inverse j)
        (zeroMatrix j) (zeroSmooth j) s (u j) (Pu j)) ∧
    (∀ j (g : P046.SignedTests.Test 4 12),
      P046.SignedTests.distribution 4 12 (s+1)
        (incomingFamily x d n hn S hS hAb anchor δ s u Pu j) g =
          P046.SignedTests.distribution 4 12 s ((cuts j).inner.signedMultiplier 12 s (u j)) g) ∧
    ‖incomingFamily x d n hn S hS hAb anchor δ s u Pu‖ ≤
      incomingGainConstant x d n hn S hS hAb anchor δ s * (‖Pu‖+‖u‖) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro j g
    exact incoming_gain_distribution x d n hn S hS hAb anchor δ s j (u j) (Pu j) (hgraph j) g
  · exact P053.E27Uniform.family_bound (A := inA) chart sets cuts leading leadingSmooth inverse
      zeroMatrix zeroSmooth s profiles u Pu

theorem incoming_same_outward_operator (j : IIndex)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4)
    (hz : z ∈ (inA).domain (chart j)) (hv : DifferentiableAt ℝ v z) :
    incomingOutwardAdjoint x d n hn S hS hAb anchor δ (j.1.1.1,j.1.2) (-(j.2 : ℝ)) v z =
      P046.Composition.realDifferential (leading j) (zeroMatrix j) v z :=
  incoming_outward_adjoint_coefficients x d n hn S hS hAb anchor δ
    (j.1.1.1,j.1.2) (-(j.2 : ℝ)) v z hz hv

end Incoming

section Outgoing
variable (δ : ℝ) (s : ℤ)
local notation "IIndex" => ((OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) × ℤ
local notation "chart" => outgoingProfileChart x d n hn
local notation "sets" => outgoingProfileSets x d n hn
local notation "cuts" => outgoingProfileCuts x d n hn
local notation "leading" => outgoingProfileLeading x d n hn S hS hAb anchor B
local notation "leadingSmooth" => outgoingProfileLeadingSmooth x d n hn S hS hAb anchor B
local notation "inverse" => outgoingProfileInverse x d n hn S hS hAb anchor B
local notation "zeroMatrix" => outgoingWeightedProfileZero x d n hn S hS hAb anchor B δ
local notation "zeroSmooth" => outgoingWeightedProfileSmooth x d n hn S hS hAb anchor B δ
local notation "originalZero" => (fun j : IIndex => outgoingOutwardZero
  x d n hn S hS hAb anchor B δ (j.1.1.1,j.1.2) (-(j.2 : ℝ)))
local notation "originalZeroSmooth" => (fun j : IIndex => outgoing_original_zero_smooth
  x d n hn S hS hAb anchor B δ (j.1.1.1,j.1.2) (-(j.2 : ℝ)))
local notation "profiles" => outgoingWeightedProfiles x d n hn S hS hAb anchor B δ s

def outgoingGainConstant : ℝ :=
  P053.E27Uniform.uniformConstant (A := outA) chart sets cuts leading leadingSmooth inverse
    zeroMatrix zeroSmooth s profiles

theorem outgoing_gain_constant_nonnegative :
    0 ≤ outgoingGainConstant x d n hn S hS hAb anchor B δ s :=
  P053.E27Uniform.uniformConstant_nonnegative (A := outA) chart sets cuts leading leadingSmooth
    inverse zeroMatrix zeroSmooth s profiles

def outgoingGain (j : IIndex) (u Pu : Chart 4 12 s) : Chart 4 12 (s+1) :=
  P053.E27.localizedValue (A := outA) (cuts j) (leading j) (leadingSmooth j) (inverse j)
    (zeroMatrix j) (zeroSmooth j) s u Pu

theorem outgoing_gain_same_E27 (j : IIndex) (u Pu : Chart 4 12 s) :
    outgoingGain x d n hn S hS hAb anchor B δ s j u Pu =
      P053.E27.localizedValue (A := outA) (cuts j) (leading j) (leadingSmooth j) (inverse j)
        (zeroMatrix j) (zeroSmooth j) s u Pu := rfl

theorem outgoing_gain_distribution (j : IIndex) (u Pu : Chart 4 12 s)
    (hgraph : P053.E27.OriginalGraph (A := outA) (cuts j) (leading j) (leadingSmooth j)
      (originalZero j) (originalZeroSmooth j) s u Pu)
    (g : P046.SignedTests.Test 4 12) :
    P046.SignedTests.distribution 4 12 (s+1)
      (outgoingGain x d n hn S hS hAb anchor B δ s j u Pu) g =
        P046.SignedTests.distribution 4 12 s ((cuts j).inner.signedMultiplier 12 s u) g := by
  have hw : P053.E27.OriginalGraph (A := outA) (cuts j) (leading j) (leadingSmooth j)
      (zeroMatrix j) (zeroSmooth j) s u Pu := by
    simpa only [outgoing_outward_zero_eq,outgoingWeightedProfileZero] using hgraph
  exact P053.E27.localizedValue_distribution (A := outA) (cuts j) (leading j)
    (leadingSmooth j) (inverse j) (zeroMatrix j) (zeroSmooth j) s u Pu hw g

theorem outgoing_gain_bound (j : IIndex) (u Pu : Chart 4 12 s) :
    ‖outgoingGain x d n hn S hS hAb anchor B δ s j u Pu‖ ≤
      outgoingGainConstant x d n hn S hS hAb anchor B δ s * (‖Pu‖+‖u‖) :=
  P053.E27Uniform.actual_value_uniform (A := outA) chart sets cuts leading leadingSmooth inverse
    zeroMatrix zeroSmooth s profiles j u Pu

/-- The outgoing end uses its original selected geometry, sign-refined
chart and outward weight in the same E27 call. -/
theorem outgoing_original_E27_call (j : IIndex) (u Pu : Chart 4 12 s)
    (hgraph : P053.E27.OriginalGraph (A := outA) (cuts j) (leading j) (leadingSmooth j)
      (originalZero j) (originalZeroSmooth j) s u Pu) :
    ∃ v : Chart 4 12 (s+1),
      v = P053.E27.localizedValue (A := outA) (cuts j) (leading j) (leadingSmooth j) (inverse j)
        (zeroMatrix j) (zeroSmooth j) s u Pu ∧
      (∀ g : P046.SignedTests.Test 4 12, P046.SignedTests.distribution 4 12 (s+1) v g =
        P046.SignedTests.distribution 4 12 s ((cuts j).inner.signedMultiplier 12 s u) g) ∧
      ‖v‖ ≤ outgoingGainConstant x d n hn S hS hAb anchor B δ s * (‖Pu‖+‖u‖) :=
  ⟨outgoingGain x d n hn S hS hAb anchor B δ s j u Pu,rfl,
    outgoing_gain_distribution x d n hn S hS hAb anchor B δ s j u Pu hgraph,
    outgoing_gain_bound x d n hn S hS hAb anchor B δ s j u Pu⟩

def outgoingFamily (u Pu : P053.E27Family.Charts (A := outA) (ι := IIndex) (r := 12) s) :
    P053.E27Family.Charts (A := outA) (ι := IIndex) (r := 12) (s+1) :=
  P053.E27Uniform.family (A := outA) chart sets cuts leading leadingSmooth inverse
    zeroMatrix zeroSmooth s profiles u Pu

theorem outgoing_family_E27_call
    (u Pu : P053.E27Family.Charts (A := outA) (ι := IIndex) (r := 12) s)
    (hgraph : ∀ j, P053.E27.OriginalGraph (A := outA) (cuts j) (leading j) (leadingSmooth j)
      (originalZero j) (originalZeroSmooth j) s (u j) (Pu j)) :
    (∀ j, outgoingFamily x d n hn S hS hAb anchor B δ s u Pu j =
      P053.E27.localizedValue (A := outA) (cuts j) (leading j) (leadingSmooth j) (inverse j)
        (zeroMatrix j) (zeroSmooth j) s (u j) (Pu j)) ∧
    (∀ j (g : P046.SignedTests.Test 4 12),
      P046.SignedTests.distribution 4 12 (s+1)
        (outgoingFamily x d n hn S hS hAb anchor B δ s u Pu j) g =
          P046.SignedTests.distribution 4 12 s ((cuts j).inner.signedMultiplier 12 s (u j)) g) ∧
    ‖outgoingFamily x d n hn S hS hAb anchor B δ s u Pu‖ ≤
      outgoingGainConstant x d n hn S hS hAb anchor B δ s * (‖Pu‖+‖u‖) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro j g
    exact outgoing_gain_distribution x d n hn S hS hAb anchor B δ s j (u j) (Pu j) (hgraph j) g
  · exact P053.E27Uniform.family_bound (A := outA) chart sets cuts leading leadingSmooth inverse
      zeroMatrix zeroSmooth s profiles u Pu

theorem outgoing_same_outward_operator (j : IIndex)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4)
    (hz : z ∈ (outA).domain (chart j)) (hv : DifferentiableAt ℝ v z) :
    outgoingOutwardAdjoint x d n hn S hS hAb anchor B δ (j.1.1.1,j.1.2) (-(j.2 : ℝ)) v z =
      P046.Composition.realDifferential (leading j) (zeroMatrix j) v z :=
  outgoing_outward_adjoint_coefficients x d n hn S hS hAb anchor B δ
    (j.1.1.1,j.1.2) (-(j.2 : ℝ)) v z hz hv

end Outgoing

#print axioms incoming_original_E27_call
#print axioms outgoing_original_E27_call
#print axioms incoming_family_E27_call
#print axioms outgoing_family_E27_call
#print axioms incoming_same_outward_operator
#print axioms outgoing_same_outward_operator

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28E27Calls
end

/-! The finite original atlas uses the same corrected weighted zero matrix
and the same outer carriers as its E27 calls.  Each bound below is requested
at one finite order.  Neither the weight nor its reciprocal is replaced by
a newly selected scalar, and no bound uniform in all orders is asserted. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option quotPrecheck false
set_option maxErrors 1
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28FiniteWeighted
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
open P038Geometry P038.Cutoffs P046Physical P053E28 NativePositiveWeights

universe u v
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
  {ι : Type v} [Fintype ι] (chart : ι → Q.D7.native.Chart)
  (K : ι → Set E4) (c : ∀ a, NestedCutoffs Q.D7.native (chart a) (K a))

theorem original_weighted_zero_jets (φ : ι → E4 → ℝ)
    (hφ : ∀ a, ContDiffOn ℝ ∞ (φ a) (Q.D7.native.domain (chart a)))
    (hne : ∀ a z, z ∈ Q.D7.native.domain (chart a) → φ a z ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : E4,
      (∑ a, if z ∈ (c a).outer.carrier then
        ‖iteratedFDeriv ℝ j
          (originalWeightedRealZero x d n S hS hAb pos anchor hn Q hReduction
            (chart a) (φ a)) z‖ else 0) ≤ C :=
  native_nested_coefficient_jets (A₀ := Q.D7.native)
    (F := Matrix (Fin 12) (Fin 12) ℝ) chart K c
    (fun a => originalWeightedRealZero x d n S hS hAb pos anchor hn Q hReduction
      (chart a) (φ a))
    (fun a => originalWeightedRealZero_smooth x d n S hS hAb pos anchor hn Q hReduction
      (chart a) (φ a) (hφ a) (hne a)) m

def original_reciprocal_zero_jets (φ : ι → E4 → ℝ)
    (hφ : ∀ a, ContDiffOn ℝ ∞ (φ a) (Q.D7.native.domain (chart a)))
    (hne : ∀ a z, z ∈ Q.D7.native.domain (chart a) → φ a z ≠ 0) (m : ℕ) :=
  original_weighted_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
    (fun a z => (φ a z)⁻¹) (fun a => (hφ a).inv (hne a))
    (fun a z hz => inv_ne_zero (hne a z hz)) m

def original_unit_weight_zero_jets (m : ℕ) :=
  original_weighted_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
    (fun _ _ => 1) (fun _ => contDiffOn_const) (fun _ _ _ => one_ne_zero) m

def original_requested_weighted_budget (φ : ι → E4 → ℝ)
    (hφ : ∀ a, ContDiffOn ℝ ∞ (φ a) (Q.D7.native.domain (chart a)))
    (hne : ∀ a z, z ∈ Q.D7.native.domain (chart a) → φ a z ≠ 0) (s : ℤ) :=
  And.intro
    (original_weighted_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
      φ hφ hne (P046.FiniteBudget.coefficientJetBudget 4 s))
    (original_reciprocal_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
      φ hφ hne (P046.FiniteBudget.coefficientJetBudget 4 s))

def original_native_weight_zero_jets (w : BaseWeight Q.D7.native) (m : ℕ) :=
  original_weighted_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
    (fun a => nativeChartWeight x d n S anchor hn Q w (chart a))
    (fun a => nativeChartWeight_smooth x d n S anchor hn Q w (chart a))
    (fun a z _ => (nativeChartWeight_pos x d n S anchor hn Q w (chart a) z).ne') m

def original_native_reciprocal_zero_jets (w : BaseWeight Q.D7.native) (m : ℕ) :=
  original_reciprocal_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
    (fun a => nativeChartWeight x d n S anchor hn Q w (chart a))
    (fun a => nativeChartWeight_smooth x d n S anchor hn Q w (chart a))
    (fun a z _ => (nativeChartWeight_pos x d n S anchor hn Q w (chart a) z).ne') m

def original_native_requested_budget (w : BaseWeight Q.D7.native) (s : ℤ) :=
  And.intro
    (original_native_weight_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
      w (P046.FiniteBudget.coefficientJetBudget 4 s))
    (original_native_reciprocal_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
      w (P046.FiniteBudget.coefficientJetBudget 4 s))

open Geometry.GG06.Rescue809
variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
  (p : ι → Completion.Surface d.disk) (bp : ∀ a, retained949Domain x d n S (p a))
  (hi : ∀ a, Q.D7.charts.finite.index (chart a) = .inr (.inr (.inl ⟨p a,bp a⟩)))

def retained_original_weight_zero_jets (m : ℕ) :=
  original_weighted_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
    (fun a => retainedChartWeight x d n S hphi (p a) (bp a))
    (fun a => retainedChartWeight_smooth x d n S anchor hn Q hphi (chart a) (p a) (bp a) (hi a))
    (fun a z hz => (retainedChartWeight_pos x d n S anchor hn Q hphi
      (chart a) (p a) (bp a) (hi a) z hz).ne') m

def retained_original_reciprocal_zero_jets (m : ℕ) :=
  original_reciprocal_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
    (fun a => retainedChartWeight x d n S hphi (p a) (bp a))
    (fun a => retainedChartWeight_smooth x d n S anchor hn Q hphi (chart a) (p a) (bp a) (hi a))
    (fun a z hz => (retainedChartWeight_pos x d n S anchor hn Q hphi
      (chart a) (p a) (bp a) (hi a) z hz).ne') m

def retained_original_requested_budget (s : ℤ) :=
  And.intro
    (retained_original_weight_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
      hphi p bp hi (P046.FiniteBudget.coefficientJetBudget 4 s))
    (retained_original_reciprocal_zero_jets x d n S hS hAb pos anchor hn Q hReduction chart K c
      hphi p bp hi (P046.FiniteBudget.coefficientJetBudget 4 s))

/-- The retained scalar is exactly Raw S.weight on its original regular
point; its already validated full-source extension supplies the axis. -/
theorem retained_weight_literal (a : ι) (z : E4)
    (hz : P026SelectedDerivative.retainedOriginalGauge x d S (p a) (bp a) z ∈
      OffAxisSource (G := S.completion) n (S.atlas.charts (p a)).chart) :
    retainedChartWeight x d n S hphi (p a) (bp a) z =
      S.weight (coverPoint n (S.atlas.charts (p a)).chart
        ⟨P026SelectedDerivative.retainedOriginalGauge x d S (p a) (bp a) z,hz⟩) :=
  retainedChartWeight_original x d n S hphi (p a) (bp a) z hz

#print axioms original_requested_weighted_budget
#print axioms original_native_requested_budget
#print axioms retained_original_requested_budget
#print axioms retained_weight_literal

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28FiniteWeighted
end

/-! The same finite boundary carrier also controls the actual full graded
RD02 zero coefficient, including the original connection wedge term and
its physical adjoint.  This does not identify it with the old flat zero. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option quotPrecheck false
set_option maxErrors 1
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff BigOperators Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ActualRD02
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261125.P003
open P038.Cutoffs P053E28
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle) (side : Bool)
  {ι : Type v} [Fintype ι]
  (chart : ι → (BoundaryActualAtlas.atlas S hS side).Chart)
  (K : ι → Set (BoundaryActualAtlas.atlas S hS side).Model)
  (c : ∀ a, NestedCutoffs (BoundaryActualAtlas.atlas S hS side) (chart a) (K a))

theorem actual_boundary_zero_jets (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m,
      ∀ z : (BoundaryActualAtlas.atlas S hS side).Model,
      (∑ a, if z ∈ (c a).outer.carrier then
        ‖iteratedFDeriv ℝ j
          (P053RD02Actual.actualZero x d S hS hAb anchor side (chart a)) z‖
        else 0) ≤ C :=
  native_nested_coefficient_jets (A₀ := BoundaryActualAtlas.atlas S hS side)
    (F := Matrix (Fin 24) (Fin 24) ℝ) chart K c
    (fun a => P053RD02Actual.actualZero x d S hS hAb anchor side (chart a))
    (fun a => P053RD02Actual.actualZero_smooth x d S hS hAb anchor side (chart a)) m

def actual_boundary_requested_zero_jets (s : ℤ) :=
  actual_boundary_zero_jets x d S hS hAb anchor side chart K c
    (P046.FiniteBudget.coefficientJetBudget 3 s)

#print axioms actual_boundary_zero_jets
#print axioms actual_boundary_requested_zero_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ActualRD02
end
