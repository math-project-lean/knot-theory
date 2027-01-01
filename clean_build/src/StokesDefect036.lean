import RetainedClosedOutside
import PullPair036
import PolarBook036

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

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ, Plane)

variable [IsManifold eu ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)
variable (R : ι → Plane → Frame4)
variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The pairing is integrable whenever its first argument has compact support. -/
theorem cross_int (h : positive_coords C ρ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (a b : NForm M 2) (ha : IsCompact (supportF a)) : Integrable (cross C ρ a b) μ := by
  have hpair : IsCompact (supportF (pair22 a b)) :=
    ha.of_isClosed_subset isClosed_closure (pair22_support a b)
  unfold cross
  exact (top_read_cont C ρ h (pair22 a b)).integrable_of_hasCompactSupport
    (top_read_compact C ρ (pair22 a b) hpair)

/-- The integral of the defect pairing is unchanged by subtracting the
exterior derivative of a compactly supported one-form from a closed two-form. -/
theorem stokes_defect (h : energy_book C ρ R) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hv : volume_charts C ρ μ) (a : NForm M 1) (b : NForm M 2)
    (ha : IsCompact (supportF a)) (hb : IsCompact (supportF b)) (hd : dForm b = 0) :
    Integrable (cross C ρ (b - dForm a) (b - dForm a)) μ ∧
      (∫ p, cross C ρ (b - dForm a) (b - dForm a) p ∂μ) =
        ∫ p, cross C ρ b b p ∂μ := by
  have hDa : IsCompact (supportF (dForm a)) :=
    ha.of_isClosed_subset isClosed_closure (d_support a)
  have hBB : Integrable (cross C ρ b b) μ := cross_int C ρ h.1 μ b b hb
  have hDaB : Integrable (cross C ρ (dForm a) b) μ :=
    cross_int C ρ h.1 μ (dForm a) b hDa
  have hDaDa : Integrable (cross C ρ (dForm a) (dForm a)) μ :=
    cross_int C ρ h.1 μ (dForm a) (dForm a) hDa
  have hTwo : Integrable (fun p ↦ (2 : ℝ) * cross C ρ (dForm a) b p) μ :=
    hDaB.const_mul 2
  have hDiff : Integrable (fun p ↦ cross C ρ b b p - 2 * cross C ρ (dForm a) b p) μ :=
    hBB.sub hTwo
  have hExpansion : cross C ρ (b - dForm a) (b - dForm a) =
      fun p ↦ cross C ρ b b p - 2 * cross C ρ (dForm a) b p +
        cross C ρ (dForm a) (dForm a) p :=
    funext (cross_sub C ρ R h b (dForm a))
  have hStokesB : (∫ p, cross C ρ (dForm a) b p ∂μ) = 0 :=
    stokes22 C ρ h.1 μ hv a b ha hd
  have hStokesDa : (∫ p, cross C ρ (dForm a) (dForm a) p ∂μ) = 0 :=
    stokes22 C ρ h.1 μ hv a (dForm a) ha (dForm_twice a)
  constructor
  · rw [hExpansion]
    exact hDiff.add hDaDa
  · rw [hExpansion, integral_add hDiff hDaDa, integral_sub hBB hTwo,
      integral_const_mul, hStokesB, hStokesDa]
    simp

#print axioms cross_int
#print axioms stokes_defect

end Knot036.Tail
end
