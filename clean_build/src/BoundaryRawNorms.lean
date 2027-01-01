import BoundaryOrdinaryIntegral
import GeometryLocalizedCompletion

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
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
open P038.BoundaryOrdinaryEnergy P038.BoundaryOrdinaryIntegral P038.Cutoffs
namespace P038.BoundaryRawNorms
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side
variable (i : ((BoundaryActualAtlas.atlas S hS side)).Chart) (Q : Set ((BoundaryActualAtlas.atlas S hS side)).Model) (hQ : IsCompact Q) (hQU : Q ⊆ ((BoundaryActualAtlas.atlas S hS side)).domain i)

include hQ hQU in
theorem finite_graph_two_sided (c : NativeCutoff A i Q) (m : ℕ) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s : boundaryCompactStage S hS side i Q,
      ‖rawGraph S hS side i Q hQ hQU m s‖^2 ≤ F * localPairEnergy S hS side i Q c m s ∧
      localPairEnergy S hS side i Q c m s ≤ G * ‖rawGraph S hS side i Q hQ hQU m s‖^2 := by
  classical
  obtain ⟨F0,G0,hF0,hG0,hfixed⟩ := P038.FiniteCoefficientEnergy.fixed_jet_two_sided
    (D:=3) slots.toContinuousLinearMap slots.injective readout
  obtain ⟨F1,G1,hF1,hG1,hint⟩ := all_order_two_sided S hS side i Q hQ hQU c m
  refine ⟨F0*F1,G1*G0*(m+1:ℕ),mul_pos hF0 hF1,by positivity,?_⟩
  intro s
  have hs : ContDiff ℝ ∞ (s.val.val i) :=
    contDiff_of_compact_inside ((A).domain_open i) hQ hQU _
      (NativeCompactCore.core_smooth s.val i) s.property.1
  let E := energy S hS side i m s.val
  let Ef := P038.FlatJetEnergy.energy 3 12 m (readout ∘ s.val.val i)
  have hpoint (x : (A).Model) : Ef x ≤ F0 * E x ∧ E x ≤ G0 * Ef x := by
    have h := hfixed m (s.val.val i) x hs.contDiffAt
    rw [← energy_eq_four_probes S hS side i m s.val x] at h
    exact h
  have hE : Integrable E volume := energy_integrable S hS side i Q hQ hQU m s
  have hEf : Integrable Ef volume := P038.PacketChartCore.graph_energy_integrable
    T i Q hQ hQU readout m s
  have hf := integral_mono hEf (hE.const_mul F0) (fun x => (hpoint x).1)
  have hg := integral_mono hE (hEf.const_mul G0) (fun x => (hpoint x).2)
  rw [integral_const_mul] at hf hg
  have hgraph := P038.PacketChartCore.graph_energy_bounds T i Q hQ hQU readout m s
  have hp := hint s
  constructor
  · calc
      _ ≤ ∫ x, Ef x := hgraph.1
      _ ≤ F0 * ∫ x, E x := hf
      _ ≤ F0 * (F1 * localPairEnergy S hS side i Q c m s) :=
        mul_le_mul_of_nonneg_left hp.1 hF0.le
      _ = _ := (mul_assoc _ _ _).symm
  · calc
      _ ≤ G1 * ∫ x, E x := hp.2
      _ ≤ G1 * (G0 * ∫ x, Ef x) := mul_le_mul_of_nonneg_left hg hG1.le
      _ ≤ G1 * (G0 * ((m+1:ℕ) * ‖rawGraph S hS side i Q hQ hQU m s‖^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgraph.2 hG0.le) hG1.le
      _ = _ := by ring

end P038.BoundaryRawNorms
