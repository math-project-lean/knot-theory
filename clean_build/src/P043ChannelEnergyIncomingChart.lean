import P043RetainedCovariantEnergy
import P043NativeMultiplierEnergy
import P053E29OriginalQuotientCoefficients
import P043GlobalAddedChartData
import P043RotationIncomingSourceMetric
import P043GlobalMetricGerm
import P043CovariantLocalNaturality
import P043RotationQuotientCore
import P043InitialFibreInstances
import P043RotationOutgoingRefinementEnergy
import P043GlobalOrderedChannelEnergy
import P043GlobalAddedChartReadback
import P043RotationCompactFullData
import P043RotationCanonicalSourceReadbacks
import P043GlobalCylinderEnergy
import P043RotationIncomingEnergy
import P043GlobalChannelJetsPrefixAssembly

set_option linter.unusedSectionVars false

set_option maxErrors 1 -- P043_REPORT_FIRST_ACTUAL_ERROR

/-! Preserved helper: P043GlobalIncomingChartEnergy. -/
section P043GlobalChannelEnergyAssemblyPart2


/-! Actual incoming cap energy in the auxiliary selection with this
original incoming chart added. The underlying compact Q and physical cap
are unchanged. The metric and coefficient readbacks imply all-rank and
all-order energy equality, then the true scalar multiplier estimate. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P026Connection P026SelectedDerivative P037OriginalFlat P043RotationNativeCoordinates
open NativeFiniteJets P039FlatSignedSource P043NativeTensorAlgebra P043NativeMultiplierEnergy
universe u

#print axioms P043ChannelDiagnosticObserver.elabObserver
run_cmd do
  let n := ``P043ChannelDiagnosticObserver.elabObserver
  let axs ← Lean.collectAxioms n
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.filter (fun a => !allowed.contains a)
  pure ()
  unless bad.isEmpty do throwError "Forbidden recursive observer axioms: {bad}"

universe uV uW
/-! Preserve the original standard ordered-tensor scalar dictionary, selected
in a generic fibre before the unchanged physical instance arguments are supplied. -/
p043_channel_observe "incoming_ordered_scalar_dictionary"
private def orderedRealHSMul
    {W : Type uW} [normed : NormedAddCommGroup W] [space : NormedSpace ℝ W]
    (q : ℕ) : HSMul ℝ (NativeOrdered 4 q W) (NativeOrdered 4 q W) :=
  inferInstance

p043_channel_observe "incoming_ordered_scalar_dictionary_eq"
private theorem orderedRealHSMul_eq
    {W : Type uW} [normed : NormedAddCommGroup W] [space : NormedSpace ℝ W]
    (q : ℕ) :
    orderedRealHSMul (W := W) (normed := normed) (space := space) q =
      (inferInstance : HSMul ℝ (NativeOrdered 4 q W) (NativeOrdered 4 q W)) := rfl

#print axioms orderedRealHSMul
#print axioms orderedRealHSMul_eq

/-! The pointwise energy identity uses only the same fibre isometry and
its already proved ordered-jet readback. -/
p043_channel_observe "incoming_isometry_energy_supplier"
private theorem norm_sq_eq_self_inner_of_isometry
    {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (v : V) (w : W) (h : w=e v) :
    ‖v‖^2=inner ℝ w w := by
  rw [h,real_inner_self_eq_norm_sq,e.norm_map]

#print axioms norm_sq_eq_self_inner_of_isometry
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (a : incomingCapBall)
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy.instTopologicalSpaceActualTwoCapAttachmentCompletion_p043GlobalChannelJetsPrefixAssembly
local notation "idx" => (Sum.inr (Sum.inl a) : Normalized809Index x d n S)
local notation "D7" => P037PairedNative.atlas x d n S hn anchor w idx
local notation "i0" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "g" => (P043GlobalAddedChartData.D8 x d n S hn anchor w hS idx).metric
local notation "Aq" => P043IncomingPhysicalAtlas.atlas x d n
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor w.B hS
local notation "Dq" => P043IncomingPhysicalAtlas.cover x d n
local notation "V" => InitialFibre x d S hS hAb anchor
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy.instNormedAddCommGroupInitialFibre_p043GlobalChannelJetsPrefixAssembly
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy.instInnerProductSpaceRealInitialFibre_p043GlobalChannelJetsPrefixAssembly
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy.selectedPointNormed
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy.selectedPointInner
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy.selectedPointSpace
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy.selectedPointModule
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy.selectedPointMulAction
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
local notation "Conn" => D01NativeCore.originalCoefficients (D7).native g F C
local notation "ConnQ" => coefficients x d S hS hAb anchor Aq gq
local notation "Bq" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 Dq
local notation "Rq" r => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 Dq r


variable {r : ℕ} (s : P043RotationQuotientAtlas.OrderedCore
    (P043IncomingPhysicalAtlas.cover x d n) (InitialFibre x d S hS hAb anchor)
    (P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 (P043IncomingPhysicalAtlas.cover x d n))
    (P043QuotientCoefficients.ordered x d S hS hAb anchor D26 (P043IncomingPhysicalAtlas.cover x d n) r))


p043_channel_observe "incoming_raw_energy"
theorem raw_energy (t : E4→NativeOrdered 4 r (F i0))
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆(D7).native.domain i0)
    (ht : ContDiffOn ℝ ∞ t U)
    (hread : ∀y∈U,∀v : Fin r→E4,colour x d n S hS hAb hn anchor w a (t y v)=s.val () y v)
    (k : ℕ) (z : E4) (hz : z∈U) :
    jetEnergy ((Conn).christoffel i0) ((Conn).coefficient i0) t k
      (Geometry.GG37.nativeMetricFrame (D7).native g i0 z) z=
      nativeJetEnergy ConnQ gq s k () z := by
  let e0 := Geometry.GG37.nativeMetricFrame (D7).native g i0 z
  have he0 (i j : Fin 4) : (gq).tensor () z (e0 i) (e0 j)=if i=j then 1 else (0 : ℝ) := by
    have hm := congrArg (fun T : E4→L[ℝ]E4→L[ℝ]ℝ => T (e0 i) (e0 j))
      (metric_read x d n S hS hn anchor w a z (hUi hz))
    exact hm.symm.trans
      (Geometry.GG37.nativeMetricFrame_orthonormal (D7).native g i0 z (hUi hz) i j)
  have hEnergy := nativeJetPairing_self_eq_energy ConnQ gq s k () z (mem_univ z)
  refine Eq.trans ?_ hEnergy
  unfold jetEnergy nativeJetPairing
  apply Finset.sum_congr rfl
  intro j hj
  have hFrame := pairing_in_any_actual_orthonormalFrame
    («V» := fun _ : (Aq).Chart => V) (q := r+j) gq () z e0 he0
    (orderedCovariantTensorJet ConnQ s j () z)
    (orderedCovariantTensorJet ConnQ s j () z)
  refine Eq.trans ?_ hFrame
  unfold coefficientEnergy
  apply Finset.sum_congr rfl
  intro b hb
  have H := raw_jets x d n S hS hAb hn anchor w D26 a s t U hU hUi ht hread j z hz
    (fun q=>e0 (b q))
  change ‖jet ((Conn).christoffel i0) ((Conn).coefficient i0) t j z (fun q=>e0 (b q))‖^2=
    inner ℝ (orderedCovariantTensorJet ConnQ s j () z (fun q=>e0 (b q)))
      (orderedCovariantTensorJet ConnQ s j () z (fun q=>e0 (b q)))
  have hPoint := norm_sq_eq_self_inner_of_isometry («V» := F i0) (W := V)
    (colour x d n S hS hAb hn anchor w a) _ _ H
  exact hPoint


section P043IncomingOrderedScalarDictionary
local instance selectedPointOrderedHSMul :
    HSMul ℝ (NativeOrdered 4 r (F i0)) (NativeOrdered 4 r (F i0)) :=
  orderedRealHSMul (W := F i0)
    (normed := selectedPointNormed x d n S hS hAb hn anchor w a)
    (space := selectedPointSpace x d n S hS hAb hn anchor w a) r

p043_channel_observe "incoming_multiplied_energy"
theorem multiplied_energy (t : E4→NativeOrdered 4 r (F i0))
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆(D7).native.domain i0)
    (ht : ContDiffOn ℝ ∞ t U)
    (hread : ∀y∈U,∀v : Fin r→E4,colour x d n S hS hAb hn anchor w a (t y v)=s.val () y v)
    (rho : E4→ℝ) (hrho : ContDiffOn ℝ ∞ rho U)
    (m : ℕ) (z : E4) (hz : z∈U) (B : ℝ) (hB : 0≤B)
    (hjets : ∀k≤m,coefficientL1 (Geometry.GG37.nativeMetricFrame (D7).native g i0 z)
      (jet ((Conn).christoffel i0) (0 : E4→E4→L[ℝ]ℝ→L[ℝ]ℝ) (scalarSeed rho) k z)≤B) :
    jetEnergy ((Conn).christoffel i0) ((Conn).coefficient i0) (fun y=>rho y • t y) m
      (Geometry.GG37.nativeMetricFrame (D7).native g i0 z) z≤
      (multiplierBudget 4 r m B)^2*nativeJetEnergy ConnQ gq s m () z := by
  have hEnergy := raw_energy x d n S hS hAb hn anchor w D26 a s t U hU hUi ht hread m z hz
  have hBound := scalar_mul_jet_energy_bound ((Conn).christoffel i0) ((Conn).coefficient i0)
    hU ((P026LC.nativeLC_smooth (D7).native g i0).mono hUi)
    ((selectedCoefficients_smooth x d S hS hAb anchor hn D7 i0).mono hUi)
    rho t hrho ht m z hz (Geometry.GG37.nativeMetricFrame (D7).native g i0 z) B hB hjets
  exact le_of_le_of_eq hBound
    (congrArg (fun E : ℝ => (multiplierBudget 4 r m B)^2 * E) hEnergy)

end P043IncomingOrderedScalarDictionary

#print axioms raw_energy
#print axioms multiplied_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy

end
end P043GlobalChannelEnergyAssemblyPart2

