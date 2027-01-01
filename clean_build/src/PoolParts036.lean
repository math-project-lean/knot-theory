import RecoverMass036
import StripBound036
import DiagonalZero036
import QuadraticDefect036
import LinearDefect036
import ColourMass036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

variable (R : ι → Plane → Frame4)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

theorem pool_parts (h : energy_book C ρ R)
    (u v : NForm M 0) (a b : NForm M 2) (ha : polar C R a 1) (hb : polar C R b 1)
    (hi : Integrable (pool C ρ u v a b) μ) :
    Integrable (fun p => ‖signal u p‖^2) μ ∧ Integrable (fun p => ‖signal v p‖^2) μ ∧
    Integrable (cross C ρ a a) μ ∧ Integrable (cross C ρ b b) μ := by
  have H (p : M) := cross_nonneg C ρ R h a ha p
  have G (p : M) := cross_nonneg C ρ R h b hb p
  refine ⟨recover_piece μ _ _ hi ((signal_cont C ρ h.1 u).norm.pow 2) (fun p => sq_nonneg _) ?_,
    recover_piece μ _ _ hi ((signal_cont C ρ h.1 v).norm.pow 2) (fun p => sq_nonneg _) ?_,
    recover_piece μ _ _ hi (top_read_cont C ρ h.1 (pair22 a a)) H ?_,
    recover_piece μ _ _ hi (top_read_cont C ρ h.1 (pair22 b b)) G ?_⟩
  all_goals
    intro p
    unfold pool
    linarith only [H p, G p, sq_nonneg ‖signal u p‖, sq_nonneg ‖signal v p‖]

#print axioms pool_parts
end Knot036.Tail
end
