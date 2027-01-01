import P046SymbolFourier
import P046SymbolFinite

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
open P038Geometry P038Commutator P046.SymbolMatrix P046.SymbolFourier I07FourierCore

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
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q

open P038.Cutoffs P046.SymbolFinite P046.SymbolBounds
local notation "CC" => originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction
local notation "ZZ" => originalComplexZero x d n S hS hAb pos anchor hn Q hReduction
local notation "ρ" => P046.CutoffGeometry.highFrequency 4

/-- The E17 finite inverse estimate in the original, fixed same-Q chart.
Ellipticity is proved by the actual normalized source/genuine-target calculation. -/
theorem original_inverse_finite_jet_bound (i : (A).Chart) {K : Set E4}
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ z ∈ K, ∀ ξ : E4, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ m (fun y => (I07FourierCore.p1dag (CC i) y ξ)⁻¹) z‖ ≤ B * ‖ξ‖⁻¹ := by
  apply inverse_finite_jet_bound (CC i) ((A).domain_open i) hK hKU
  · exact originalComplexLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i
  · intro z hz ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ)

/-- The full spatial jets of the literal q made with E16's same middle cutoff. -/
theorem original_middle_q_finite_jet_bound (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ z ξ : E4,
      ‖iteratedFDeriv ℝ m (fun y => I07FourierCore.q (CC i) c.middle.value ρ y ξ) z‖ ≤
        B * P046.FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  apply q_finite_global_jet_bound (CC i) c.middle.value ((A).domain_open i)
    c.middle.compact_carrier c.middle.carrier_subset c.middle.smooth c.middle.support_subset
  · exact originalComplexLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i
  · intro z hz ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ)

/-- The actual normalized zeroth-order term is retained in every jet of b. -/
theorem original_middle_b_finite_jet_bound (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ z ξ : E4,
      ‖iteratedFDeriv ℝ m (fun y => I07FourierCore.b (CC i) (ZZ i) c.middle.value ρ y ξ) z‖ ≤
        B * P046.FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  apply b_finite_global_jet_bound (CC i) (ZZ i) c.middle.value ((A).domain_open i)
    c.middle.compact_carrier c.middle.carrier_subset c.middle.smooth c.middle.support_subset
  · exact originalComplexLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i
  · exact originalComplexZero_smooth x d n S hS hAb pos anchor hn Q hReduction i
  · intro z hz ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ)

/-- The same E16 witness and actual inverse are fed to the E19--E22 interface.
Its value is the actual I07 q action, not a new representative symbol. -/
def original_middle_qFinite (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) : P046.SymbolOperator.FiniteSymbol 4 12 12 s :=
  qFinite (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i)
    c.middle.value ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset
    (originalComplexLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i)
    (fun z hz ξ hξ => (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ)) s

/-- The actual leading coefficient remains fixed when a proven original weight
conjugation supplies its exact new zeroth-order matrix. -/
def original_middle_bFiniteWithZero (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (C₀ : E4 → Matrix (Fin 12) (Fin 12) ℝ)
    (hC₀ : ContDiffOn ℝ ∞ (fun y => I07FourierCore.complexifyMatrix (C₀ y)) ((A).domain i))
    (s : ℤ) : P046.SymbolOperator.FiniteSymbol 4 12 12 s :=
  bFinite (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i)
    c.middle.value ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset
    (originalComplexLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i)
    (fun z hz ξ hξ => (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ)) C₀ hC₀ s

def original_middle_bFinite (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) : P046.SymbolOperator.FiniteSymbol 4 12 12 s :=
  original_middle_bFiniteWithZero x d n S hS hAb pos anchor hn Q hReduction i c
    (originalRealZero x d n S hS hAb pos anchor hn Q hReduction i)
    (originalComplexZero_smooth x d n S hS hAb pos anchor hn Q hReduction i) s

theorem original_middle_qFinite_value (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (z ξ : E4) :
    (original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s).value z ξ =
      P046.Composition.action 12 (I07FourierCore.q (CC i) c.middle.value ρ z ξ) := rfl

theorem original_middle_bFinite_value (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (z ξ : E4) :
    (original_middle_bFinite x d n S hS hAb pos anchor hn Q hReduction i c s).value z ξ =
      P046.Composition.action 12 (I07FourierCore.b (CC i) (ZZ i) c.middle.value ρ z ξ) := rfl

/-- The constructed original E16 witness itself is consumed here, at the
same native chart and same compact stage, for every requested signed order. -/
def original_E16_qFinite (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (s : ℤ) :
    P046.SymbolOperator.FiniteSymbol 4 12 12 s :=
  original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i
    (originalNestedCutoffs x d n S anchor hn Q i K hK hKU) s

def original_E16_bFinite (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (s : ℤ) :
    P046.SymbolOperator.FiniteSymbol 4 12 12 s :=
  original_middle_bFinite x d n S hS hAb pos anchor hn Q hReduction i
    (originalNestedCutoffs x d n S anchor hn Q i K hK hKU) s

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
