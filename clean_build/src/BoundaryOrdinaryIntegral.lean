import BoundaryOrdinaryIntegralBase
import TwoEnergyBounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteJets NativeCompactTestStages
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualPairOrderedCore BoundaryActualJetFamilies BoundaryActualConnection
open P033OriginalBoundaryNegativeDual
open P038.FamilyJets P038.BoundaryCoordinates P038.BoundaryStageProjections
open P038.FamilyCovariantEnergy P038.Cutoffs
namespace P038.BoundaryOrdinaryIntegral
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "C" => connection S hS side
local notation "hC" => coefficient_smooth S hS side
local notation "hΓ" => christoffel_smooth S hS side
local notation "B" => (fun _ : (A).Chart => colour)
local notation "g" => BoundaryActualMetric.metric S hS side
variable (i : ((BoundaryActualAtlas.atlas S hS side)).Chart) (Q : Set ((BoundaryActualAtlas.atlas S hS side)).Model) (hQ : IsCompact Q) (hQU : Q ⊆ ((BoundaryActualAtlas.atlas S hS side)).domain i)

include hQ hQU in
theorem all_order_two_sided (c : NativeCutoff A i Q) (m : ℕ) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s : boundaryCompactStage S hS side i Q,
      (∫ x, P038.BoundaryOrdinaryEnergy.energy S hS side i m s.val x) ≤
        F * localPairEnergy S hS side i Q c m s ∧
      localPairEnergy S hS side i Q c m s ≤
        G * (∫ x, P038.BoundaryOrdinaryEnergy.energy S hS side i m s.val x) := by
  have hc : HasCompactSupport c.value :=
    HasCompactSupport.intro c.compact_carrier (fun x hx => cutoff_zero_of_out c.support_subset hx)
  have hone : ∀ x ∈ Q, c.value x = 1 := fun x hx => c.one x (c.contains hx)
  obtain ⟨F0,G0,hF0,hG0,h0⟩ := P038.FamilyCovariantIntegral.original_local_integral_two_sided
    B C hC hΓ g i 0 m (rankTransport S hS side 0) Q hQ hQU c.value (I06956.metricDensity g i)
    c.smooth.continuous hc (c.support_subset.trans c.carrier_subset) hone
    (I06956.metricDensity_smooth g i).continuousOn (I06956.metricDensity_positive g i)
  obtain ⟨F1,G1,hF1,hG1,h1⟩ := P038.FamilyCovariantIntegral.original_local_integral_two_sided
    B C hC hΓ g i 1 m (rankTransport S hS side 1) Q hQ hQU c.value (I06956.metricDensity g i)
    c.smooth.continuous hc (c.support_subset.trans c.carrier_subset) hone
    (I06956.metricDensity_smooth g i).continuousOn (I06956.metricDensity_positive g i)

  let e0 := fun s : boundaryCompactStage S hS side i Q =>
    ∫ x, ordinaryEnergy B C i 0 m (rankTransport S hS side 0) (scalarCore S hS side s.val) x
  let e1 := fun s : boundaryCompactStage S hS side i Q =>
    ∫ x, ordinaryEnergy B C i 1 m (rankTransport S hS side 1) (covectorCore S hS side s.val) x
  let p0 := fun s : boundaryCompactStage S hS side i Q =>
    familyLocalPairing C g m i c.value (I06956.metricDensity g i) volume
      (scalarCore S hS side s.val) (scalarCore S hS side s.val)
  let p1 := fun s : boundaryCompactStage S hS side i Q =>
    familyLocalPairing C g m i c.value (I06956.metricDensity g i) volume
      (covectorCore S hS side s.val) (covectorCore S hS side s.val)
  have he0 : ∀ s, 0 ≤ e0 s := fun s => integral_nonneg (ordinaryEnergy_nonneg B C i 0 m _ _)
  have he1 : ∀ s, 0 ≤ e1 s := fun s => integral_nonneg (ordinaryEnergy_nonneg B C i 1 m _ _)
  have hb0 : ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s, e0 s ≤ F*p0 s ∧ p0 s ≤ G*e0 s :=
    ⟨F0,G0,hF0,hG0,fun s => h0 (scalarStage S hS side i Q s)⟩
  have hb1 : ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s, e1 s ≤ F*p1 s ∧ p1 s ≤ G*e1 s :=
    ⟨F1,G1,hF1,hG1,fun s => h1 (covectorStage S hS side i Q s)⟩
  obtain ⟨F,G,hF,hG,hbound⟩ := P038.TwoEnergyBounds.add_two e0 e1 p0 p1 he0 he1 hb0 hb1
  refine ⟨F,G,hF,hG,?_⟩
  intro s
  have hc0 := P038.FamilyCovariantIntegral.ordinary_continuous_compact
    B C hC hΓ i 0 m (rankTransport S hS side 0) Q hQ hQU (scalarStage S hS side i Q s)
  have hc1 := P038.FamilyCovariantIntegral.ordinary_continuous_compact
    B C hC hΓ i 1 m (rankTransport S hS side 1) Q hQ hQU (covectorStage S hS side i Q s)
  have hi0 : Integrable (ordinaryEnergy B C i 0 m (rankTransport S hS side 0) (scalarCore S hS side s.val)) volume :=
    hc0.1.integrable_of_hasCompactSupport hc0.2
  have hi1 : Integrable (ordinaryEnergy B C i 1 m (rankTransport S hS side 1) (covectorCore S hS side s.val)) volume :=
    hc1.1.integrable_of_hasCompactSupport hc1.2
  unfold P038.BoundaryOrdinaryEnergy.energy
  rw [integral_add hi0 hi1]
  exact hbound s

end P038.BoundaryOrdinaryIntegral
