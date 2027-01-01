import BoundaryEnergyIdentity
import BoundaryOrdinaryEnergy
import BoundaryStageProjections
import FamilyCompactJetSupport

/-! The original compact-stage jets vanish off their compact support even
on the canonical zero extension. The physical norm identity therefore uses
the full Euclidean volume integral required by the E15 completion maps. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryActualPairOrderedCore BoundaryActualJetFamilies BoundaryActualConnection
open P033OriginalBoundaryNegativeDual
open P038.BoundaryStageProjections
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "C" => connection S hS side
local notation "g" => BoundaryActualMetric.metric S hS side

theorem boundaryStage_pairJetEnergy_zero_outside (i : (A).Chart) (Q : Set (A).Model)
    (hQ : IsCompact Q) (m : ℕ) (s : boundaryCompactStage S hS side i Q)
    (x : (A).Model) (hx : x ∉ Q) : pairJetEnergy S hS side s.val m i x = 0 := by
  rw [← P038.BoundaryOrdinaryEnergy.family_pair_energy S hS side i m s.val x]
  have h0 := P038.FamilyCompactJetSupport.covariant_energy_zero_outside C g i Q hQ.isClosed
    (scalarCore S hS side s.val) (scalarStage S hS side i Q s).property.1 m x hx
  have h1 := P038.FamilyCompactJetSupport.covariant_energy_zero_outside C g i Q hQ.isClosed
    (covectorCore S hS side s.val) (covectorStage S hS side i Q s).property.1 m x hx
  rw [h0,h1,add_zero]

theorem originalBoundaryHm_norm_sq_volume (i : (A).Chart) (Q : Set (A).Model)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (circle0 : Circle) (m : ℕ)
    (s : boundaryCompactStage S hS side i Q) :
    ‖BoundaryActualSobolev.hmInsertion S hS side circle0 m s.val‖ ^ 2 =
      ∫ x, originalBoundaryDensity S hS side i x * pairJetEnergy S hS side s.val m i x := by
  rw [originalBoundaryHm_norm_sq_integral S hS side i Q hQ hQU circle0 m s]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [boundaryStage_pairJetEnergy_zero_outside S hS side i Q hQ m s x (fun h => hx (hQU h)),mul_zero]

theorem originalBoundaryHm_norm_sq_orderFactor (i : (A).Chart) (Q : Set (A).Model)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (circle0 : Circle) (m : ℕ)
    (s : boundaryCompactStage S hS side i Q) :
    ‖BoundaryActualSobolev.hmInsertion S hS side circle0 m s.val‖ ^ 2 =
      ((A).order i : ℝ)⁻¹ * ∫ x, I06956.metricDensity g i x * pairJetEnergy S hS side s.val m i x := by
  rw [originalBoundaryHm_norm_sq_volume S hS side i Q hQ hQU circle0 m s]
  simp only [originalBoundaryDensity,mul_assoc]
  exact integral_const_mul _ _

#print axioms originalBoundaryHm_norm_sq_volume
#print axioms originalBoundaryHm_norm_sq_orderFactor
end P038.BoundaryDensity
