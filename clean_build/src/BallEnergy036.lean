import LocalWeight036
import FrameEstimate036
import K036IncomingMassChart
import CylinderTargetInverse
import StripBound036
import RightBackEnergy
import CapClosedSquare
import CompactDivergence036
import LocalGreen036
import InteriorClip036
import Coeval036
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036
import ColourPrimitive036
import NormalAxis036
import PoleSign036
import TwoDisks036
import ColourSquares036
import PrimalPolar036
import DualGradient036
import FieldTests036
import BlocksMultiply036
import StokesDefect036
import WeakClosedCap036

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
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

/-- Weighted oscillation on a closed chart ball is controlled by the
intrinsic energy of the exterior derivative there. -/
theorem ball_energy (h : energy_book C ρ R) (i : ι) (b : Plane) {r : ℝ} (hr : 0 < r)
    (hk : Metric.closedBall b r ⊆ (C i).target) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a : NForm M 0, ∃ c : ℂ,
      (∫ z in Metric.closedBall b r, ρ i z * ‖signal a ((C i).symm z) - c‖ ^ 2 ∂volume) ≤
        L * ∫ z in Metric.closedBall b r,
          ρ i z * field_pair C R (dForm a) (dForm a) ((C i).symm z) ∂volume := by
  let S := Metric.closedBall b r
  have hS : IsCompact S := isCompact_closedBall b r
  have hρ : ContinuousOn (ρ i) S := (h.1.2.1 i).mono hk
  have hρpos : ∀ z ∈ S, 0 < ρ i z := fun z hz ↦ h.1.2.2.1 i z (hk hz)
  obtain ⟨K, hK, hBall⟩ := weighted_ball b hr (ρ i) hρ hρpos
  obtain ⟨D, hD, hFrame⟩ := uniform_frame_estimate (R i) (h.2.1 i) S hS hk
  refine ⟨K * D, mul_nonneg hK hD, fun a ↦ ?_⟩
  let f : Plane → ℂ := signal a ∘ (C i).symm
  let E (z : Plane) : ℝ := field_pair C R (dForm a) (dForm a) ((C i).symm z)
  have hf (z : Plane) (hz : z ∈ S) : ContDiffAt ℝ 1 f z :=
    ((signal_smooth a (C i)).contDiffAt ((C i).open_target.mem_nhds (hk hz))).of_le (by simp)
  obtain ⟨c, hc⟩ := hBall f hf
  refine ⟨c, ?_⟩
  have hDeriv : ContinuousOn (fderiv ℝ f) S := fun z hz ↦
    ((hf z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have hEnergy : ContinuousOn E S :=
    (field_cont C ρ R h (dForm a) (dForm a)).comp_continuousOn
      ((C i).symm.contMDiffOn.continuousOn.mono hk)
  have hLeft : IntegrableOn (fun z ↦ ρ i z * ‖fderiv ℝ f z‖ ^ 2) S volume :=
    (hρ.mul (hDeriv.norm.pow 2)).integrableOn_compact hS
  have hRight : IntegrableOn (fun z ↦ D * (ρ i z * E z)) S volume :=
    ((hρ.mul hEnergy).integrableOn_compact hS).const_mul D
  have hPoint (z : Plane) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ^ 2 ≤ D * E z := by
    have hSq : E z = ∑ j, ‖fderiv ℝ f z (frameVector (R i z) j)‖ ^ 2 := by
      change field_pair C R (dForm a) (dForm a) ((C i).symm z) = _
      rw [field_sq_chart C ρ R h (dForm a) i z (hk hz)]
      apply Finset.sum_congr rfl
      intro j _
      rw [signal_deriv a (C i) z (hk hz)]
      <;> rfl
    rw [hSq]
    exact hFrame z hz (fderiv ℝ f z)
  have hEstimate : (∫ z in S, ρ i z * ‖fderiv ℝ f z‖ ^ 2 ∂volume) ≤
      D * ∫ z in S, ρ i z * E z ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hLeft hRight hS.measurableSet (fun z hz ↦ ?_)
    calc
      _ ≤ ρ i z * (D * E z) :=
        mul_le_mul_of_nonneg_left (hPoint z hz) (hρpos z hz).le
      _ = _ := mul_left_comm _ _ _
  exact hc.trans ((mul_le_mul_of_nonneg_left hEstimate hK).trans_eq (mul_assoc _ _ _).symm)

#print axioms ball_energy

end Knot036.Tail
end
