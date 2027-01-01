import P046CompositionReal
import P046SymbolFourier
import P046CutoffGeometry
import P046SymbolRegularity
import P046CompositionIntegral
import P046CompositionSymbolRegularity

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators Matrix Matrix.Norms.Elementwise

namespace P046.Composition
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier

theorem realPart_ofReal_smul (r : ℕ) (c : ℝ) (v : Fibre r) :
    coefficientRealPart r ((c : ℂ) • v) = c • coefficientRealPart r v := by
  ext j
  change (((c : ℂ) * v j).re) = c * (v j).re
  simp

end P046.Composition

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
open P038Geometry P038Commutator P046.SymbolMatrix P046.SymbolFourier
open NativeFiniteFourier P038.Cutoffs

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
local notation "CC" => originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction
local notation "ZZ" => originalComplexZero x d n S hS hAb pos anchor hn Q hReduction
local notation "ρ" => P046.CutoffGeometry.highFrequency 4

/-- The real matrix expression is the actual normalized localized adjoint.
In particular its zero-order coefficient still contains the original
inverse-frame derivative, connection and half density terms. -/
theorem original_realDifferential_readback (i : (A).Chart)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) (hz : z ∈ (A).domain i)
    (hv : DifferentiableAt ℝ v z) :
    P046.Composition.realDifferential
      (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i)
      (originalRealZero x d n S hS hAb pos anchor hn Q hReduction i) v z =
        originalLocalizedAdjoint x d n S hS hAb pos anchor hn Q hReduction i v z := by
  rw [originalLocalizedAdjoint_coefficients x d n S hS hAb pos anchor hn Q hReduction
    i v z hz hv]
  simp only [P046.Composition.realDifferential, originalRealLeading,
    originalRealZero, clmMatrix_action]
  simp only [EuclideanSpace.basisFun_apply]

theorem original_complexDifferential_readback (i : (A).Chart)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) (hz : z ∈ (A).domain i)
    (hv : DifferentiableAt ℝ v z) :
    P046.Composition.differential (CC i) (ZZ i)
      (fun y => coefficientComplexify 12 (v y)) z =
      coefficientComplexify 12
        (originalLocalizedAdjoint x d n S hS hAb pos anchor hn Q hReduction i v z) := by
  change P046.Composition.differential
    (I07FourierCore.complexifyCoefficients
      (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i))
    (fun y => I07FourierCore.complexifyMatrix
      (originalRealZero x d n S hS hAb pos anchor hn Q hReduction i y)) _ _ = _
  rw [P046.Composition.differential_complexify _ _ v z hv,
    original_realDifferential_readback x d n S hS hAb pos anchor hn Q hReduction i v z hz hv]

/-- Actual E17 inverse cancellation with E16's middle cutoff and the unchanged
original I07 high-pass cutoff; the origin is handled by the zero branch. -/
theorem original_middle_principal_q (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (z : E4) (hz : z ∈ (A).domain i) (ξ : E4) :
    I07FourierCore.p1dag (CC i) z ξ * I07FourierCore.q (CC i) c.middle.value ρ z ξ =
      ((c.middle.value z * ρ ξ : ℝ) : ℂ) • (1 : I07FourierCore.Mat 12) := by
  apply P046.Composition.principal_q
  · exact P046.CutoffGeometry.highFrequency_zero_of_norm_le_one 4 0 (by simp)
  · intro η hη
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i z hz η hη)

theorem original_middle_remainder_readback (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (z ξ : E4) :
    P046.Composition.remainder (CC i) (ZZ i)
      (I07FourierCore.q (CC i) c.middle.value ρ) z ξ =
      I07FourierCore.b (CC i) (ZZ i) c.middle.value ρ z ξ := rfl

theorem original_middle_q_smooth (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) :
    ContDiff ℝ ∞ (Function.uncurry (I07FourierCore.q (CC i) c.middle.value ρ)) := by
  apply P046.SymbolRegularity.q_joint_smooth (CC i) c.middle.value ρ
    ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset
    (P046.CutoffGeometry.highFrequency_smooth 4)
    (P046.CutoffGeometry.highFrequency_zero_near_zero 4)
  · intro j
    exact originalComplexLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i j
  · intro y hy ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i y hy ξ hξ)

theorem original_middle_b_smooth (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) :
    ContDiff ℝ ∞ (Function.uncurry (I07FourierCore.b (CC i) (ZZ i) c.middle.value ρ)) := by
  apply P046.SymbolRegularity.b_joint_smooth (CC i) (ZZ i) c.middle.value ρ
    ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset c.middle.support_subset
  · intro j
    exact originalComplexLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i j
  · exact originalComplexZero_smooth x d n S hS hAb pos anchor hn Q hReduction i
  · exact original_middle_q_smooth x d n S hS hAb pos anchor hn Q hReduction i c

theorem original_middle_q_composition_of_bounds (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K)
    (u : SchwartzMap E4 (EuclideanSpace ℂ (Fin 12))) (z : E4) (hz : z ∈ (A).domain i)
    (B₀ B₁ : ℝ)
    (hqbound : ∀ y ξ, ‖I07FourierCore.q (CC i) c.middle.value ρ y ξ‖ ≤ B₀)
    (hdqbound : ∀ y ξ,
      ‖fderiv ℝ (fun w => I07FourierCore.q (CC i) c.middle.value ρ w ξ) y‖ ≤ B₁) :
    P046.Composition.differential (CC i) (ZZ i)
      (I07FourierCore.OpQ (CC i) c.middle.value ρ u) z =
      (c.middle.value z : ℂ) • I07FourierCore.Op
        (fun _ ξ => (ρ ξ : ℂ) • (1 : I07FourierCore.Mat 12)) u z +
      I07FourierCore.OpB (CC i) (ZZ i) c.middle.value ρ u z := by
  have hs := original_middle_q_smooth x d n S hS hAb pos anchor hn Q hReduction i c
  have hds := P046.SymbolRegularity.q_spatialFDeriv_joint_smooth (CC i) c.middle.value ρ hs
  apply P046.Composition.original_q_composition_of_symbol_bounds (B₀ := B₀) (B₁ := B₁) (CC i) (ZZ i)
    c.middle.value ρ u z Set.univ (by simp)
    (P046.CutoffGeometry.highFrequency_zero_of_norm_le_one 4 0 (by simp))
    (P046.CutoffGeometry.highFrequency_smooth 4).continuous
  · intro ξ
    rw [abs_of_nonneg (P046.CutoffGeometry.highFrequency_range 4 ξ).1]
    exact (P046.CutoffGeometry.highFrequency_range 4 ξ).2
  · intro ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ)
  · intro y
    exact hs.continuous.comp (continuous_const.prodMk continuous_id)
  · exact hds.continuous.comp (continuous_const.prodMk continuous_id)
  · exact fun y _ ξ => hqbound y ξ
  · exact fun y _ ξ => hdqbound y ξ
  · intro ξ y _
    exact ((hs.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt

theorem original_middle_OpQ_differentiable_of_bounds (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (u : SchwartzMap E4 (EuclideanSpace ℂ (Fin 12)))
    (z : E4) (B₀ B₁ : ℝ)
    (hqbound : ∀ y ξ, ‖I07FourierCore.q (CC i) c.middle.value ρ y ξ‖ ≤ B₀)
    (hdqbound : ∀ y ξ,
      ‖fderiv ℝ (fun w => I07FourierCore.q (CC i) c.middle.value ρ w ξ) y‖ ≤ B₁) :
    DifferentiableAt ℝ (I07FourierCore.OpQ (CC i) c.middle.value ρ u) z := by
  have hs := original_middle_q_smooth x d n S hS hAb pos anchor hn Q hReduction i c
  have hds := P046.SymbolRegularity.q_spatialFDeriv_joint_smooth (CC i) c.middle.value ρ hs
  apply (P046.Composition.original_Op_hasFDerivAt_of_symbol_bounds
    (I07FourierCore.q (CC i) c.middle.value ρ) u z Set.univ (by simp)
    (fun y => hs.continuous.comp (continuous_const.prodMk continuous_id))
    (hds.continuous.comp (continuous_const.prodMk continuous_id))
    B₀ B₁ (fun y _ ξ => hqbound y ξ) (fun y _ ξ => hdqbound y ξ) ?_).differentiableAt
  intro ξ y _
  exact ((hs.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt

/-- The actual normalized geometric adjoint applied to the real Fourier
output, on original real Schwartz inputs. No alternate graph or changed C₀
is introduced by the complex Fourier computation. -/
theorem original_middle_real_composition_of_bounds (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K)
    (u : SchwartzMap E4 (EuclideanSpace ℝ (Fin 12))) (z : E4) (hz : z ∈ (A).domain i)
    (B₀ B₁ : ℝ)
    (hqbound : ∀ y ξ, ‖I07FourierCore.q (CC i) c.middle.value ρ y ξ‖ ≤ B₀)
    (hdqbound : ∀ y ξ,
      ‖fderiv ℝ (fun w => I07FourierCore.q (CC i) c.middle.value ρ w ξ) y‖ ≤ B₁) :
    originalLocalizedAdjoint x d n S hS hAb pos anchor hn Q hReduction i
      (fun y => coefficientRealPart 12
        (I07FourierCore.OpQ (CC i) c.middle.value ρ (complexifySchwartz 4 12 u) y)) z =
      c.middle.value z • coefficientRealPart 12
        (I07FourierCore.Op (fun _ ξ => (ρ ξ : ℂ) • (1 : I07FourierCore.Mat 12))
          (complexifySchwartz 4 12 u) z) +
      coefficientRealPart 12
        (I07FourierCore.OpB (CC i) (ZZ i) c.middle.value ρ (complexifySchwartz 4 12 u) z) := by
  let v := I07FourierCore.OpQ (CC i) c.middle.value ρ (complexifySchwartz 4 12 u)
  have hv := original_middle_OpQ_differentiable_of_bounds x d n S hS hAb pos anchor hn Q hReduction
    i c (complexifySchwartz 4 12 u) z B₀ B₁ hqbound hdqbound
  have hreal := P046.Composition.differential_realPart
    (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i)
    (originalRealZero x d n S hS hAb pos anchor hn Q hReduction i) v z hv
  have hphys := original_realDifferential_readback x d n S hS hAb pos anchor hn Q hReduction
    i (fun y => coefficientRealPart 12 (v y)) z hz
      ((coefficientRealPart 12).differentiableAt.comp z hv)
  have hcomp := original_middle_q_composition_of_bounds x d n S hS hAb pos anchor hn Q hReduction
    i c (complexifySchwartz 4 12 u) z hz B₀ B₁ hqbound hdqbound
  change coefficientRealPart 12 (P046.Composition.differential (CC i) (ZZ i) v z) = _ at hreal
  rw [← hphys, ← hreal, hcomp, map_add]
  congr 1
  exact P046.Composition.realPart_ofReal_smul 12 _ _

/-- E18 supplies the two finite bounds needed by the exact integral
calculation; these are proved from the same physical E17 inverse. -/
theorem original_middle_uniform_first_jet_bound (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ y ξ, ‖I07FourierCore.q (CC i) c.middle.value ρ y ξ‖ ≤ B) ∧
      (∀ y ξ, ‖fderiv ℝ (fun w => I07FourierCore.q (CC i) c.middle.value ρ w ξ) y‖ ≤ B) := by
  apply P046.CompositionSymbolRegularity.q_uniform_first_jet_bound (CC i) c.middle.value
    ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset
  · intro j
    exact originalComplexLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i j
  · intro y hy ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (original_p1dag_isUnit x d n S hS hAb pos anchor hn Q hReduction i y hy ξ hξ)

/-- Exact E23 complex composition, with all derivative-under-integral
and integrability side conditions discharged by the proved E18 estimates. -/
theorem original_middle_q_composition (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K)
    (u : SchwartzMap E4 (EuclideanSpace ℂ (Fin 12))) (z : E4) (hz : z ∈ (A).domain i) :
    P046.Composition.differential (CC i) (ZZ i)
      (I07FourierCore.OpQ (CC i) c.middle.value ρ u) z =
      (c.middle.value z : ℂ) • I07FourierCore.Op
        (fun _ ξ => (ρ ξ : ℂ) • (1 : I07FourierCore.Mat 12)) u z +
      I07FourierCore.OpB (CC i) (ZZ i) c.middle.value ρ u z := by
  obtain ⟨B,_,hq,hdq⟩ := original_middle_uniform_first_jet_bound x d n S hS hAb pos anchor hn Q hReduction i c
  exact original_middle_q_composition_of_bounds x d n S hS hAb pos anchor hn Q hReduction i c u z hz B B hq hdq

theorem original_middle_OpQ_differentiable (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (u : SchwartzMap E4 (EuclideanSpace ℂ (Fin 12)))
    (z : E4) : DifferentiableAt ℝ (I07FourierCore.OpQ (CC i) c.middle.value ρ u) z := by
  obtain ⟨B,_,hq,hdq⟩ := original_middle_uniform_first_jet_bound x d n S hS hAb pos anchor hn Q hReduction i c
  exact original_middle_OpQ_differentiable_of_bounds x d n S hS hAb pos anchor hn Q hReduction i c u z B B hq hdq

/-- Actual normalized geometric E23, on the original real test functions,
with no analytic premise besides the original geometric chart data. -/
theorem original_middle_real_composition (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K)
    (u : SchwartzMap E4 (EuclideanSpace ℝ (Fin 12))) (z : E4) (hz : z ∈ (A).domain i) :
    originalLocalizedAdjoint x d n S hS hAb pos anchor hn Q hReduction i
      (fun y => coefficientRealPart 12
        (I07FourierCore.OpQ (CC i) c.middle.value ρ (complexifySchwartz 4 12 u) y)) z =
      c.middle.value z • coefficientRealPart 12
        (I07FourierCore.Op (fun _ ξ => (ρ ξ : ℂ) • (1 : I07FourierCore.Mat 12))
          (complexifySchwartz 4 12 u) z) +
      coefficientRealPart 12
        (I07FourierCore.OpB (CC i) (ZZ i) c.middle.value ρ (complexifySchwartz 4 12 u) z) := by
  obtain ⟨B,_,hq,hdq⟩ := original_middle_uniform_first_jet_bound x d n S hS hAb pos anchor hn Q hReduction i c
  exact original_middle_real_composition_of_bounds x d n S hS hAb pos anchor hn Q hReduction i c u z hz B B hq hdq

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
