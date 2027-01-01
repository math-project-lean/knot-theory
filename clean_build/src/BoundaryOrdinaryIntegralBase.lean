import BoundaryOrdinaryEnergy
import BoundaryStageProjections
import FamilyCovariantIntegral

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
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


def localPairEnergy (i : (A).Chart) (Q : Set BoundaryI01Atlas.E3) (c : NativeCutoff (M := S3) A i Q) (m : ℕ)
    (s : boundaryCompactStage S hS side i Q) : ℝ :=
  familyLocalPairing C g m i c.value (I06956.metricDensity g i) volume
    (scalarCore S hS side s.val) (scalarCore S hS side s.val) +
  familyLocalPairing C g m i c.value (I06956.metricDensity g i) volume
    (covectorCore S hS side s.val) (covectorCore S hS side s.val)

theorem energy_integrable (i : (A).Chart) (Q : Set BoundaryI01Atlas.E3)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (m : ℕ) (s : boundaryCompactStage S hS side i Q) :
    Integrable (P038.BoundaryOrdinaryEnergy.energy S hS side i m s.val) volume := by
  have h0 := P038.FamilyCovariantIntegral.ordinary_continuous_compact
    B C hC hΓ i 0 m (rankTransport S hS side 0) Q hQ hQU (scalarStage S hS side i Q s)
  have h1 := P038.FamilyCovariantIntegral.ordinary_continuous_compact
    B C hC hΓ i 1 m (rankTransport S hS side 1) Q hQ hQU (covectorStage S hS side i Q s)
  exact (h0.1.integrable_of_hasCompactSupport h0.2).add (h1.1.integrable_of_hasCompactSupport h1.2)

theorem localPairEnergy_integral (i : (A).Chart) (Q : Set BoundaryI01Atlas.E3)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (c : NativeCutoff (M := S3) A i Q) (m : ℕ)
    (s : boundaryCompactStage S hS side i Q) :
    localPairEnergy S hS side i Q c m s =
      ((A).order i : ℝ)⁻¹ * ∫ x, I06956.metricDensity g i x * pairJetEnergy S hS side s.val m i x := by
  have hc : HasCompactSupport c.value :=
    HasCompactSupport.intro c.compact_carrier (fun x hx => cutoff_zero_of_out c.support_subset hx)
  have h0 := familyLocalPairing_integrand_integrable C g m i c.value (I06956.metricDensity g i)
    volume hC hΓ c.smooth.continuous hc (c.support_subset.trans c.carrier_subset)
    (I06956.metricDensity_smooth g i).continuousOn (scalarCore S hS side s.val) (scalarCore S hS side s.val)
  have h1 := familyLocalPairing_integrand_integrable C g m i c.value (I06956.metricDensity g i)
    volume hC hΓ c.smooth.continuous hc (c.support_subset.trans c.carrier_subset)
    (I06956.metricDensity_smooth g i).continuousOn (covectorCore S hS side s.val) (covectorCore S hS side s.val)
  have hz0 := P038.FamilyCompactJetSupport.localized_integrand C g i Q hQ.isClosed
    (scalarCore S hS side s.val) (scalarStage S hS side i Q s).property.1 m
    c.value (I06956.metricDensity g i) hQU (fun x hx => c.one x (c.contains hx))
  have hz1 := P038.FamilyCompactJetSupport.localized_integrand C g i Q hQ.isClosed
    (covectorCore S hS side s.val) (covectorStage S hS side i Q s).property.1 m
    c.value (I06956.metricDensity g i) hQU (fun x hx => c.one x (c.contains hx))
  rw [hz0] at h0
  rw [hz1] at h1
  unfold localPairEnergy familyLocalPairing
  rw [hz0,hz1,← mul_add,← integral_add h0 h1]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← mul_add,P038.BoundaryOrdinaryEnergy.family_pair_energy]


end P038.BoundaryOrdinaryIntegral
