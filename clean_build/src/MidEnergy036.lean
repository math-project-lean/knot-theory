import AddedCapsRead
import RetainedBackEnergy
import IncomingZone
import TargetMatch
import FlatTargetMatch036
import CochainOff036
import OrdinaryExtension036
import TopEval036
import PointMultiplicity036
import ClampedSeed036
import ActualCycle036
import RelativePeriod036
import ExactPole036
import OpenEnergy036
import InnerCut036
import PrimalGradient036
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

theorem mid_energy (h : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (r : M → ℝ) (hr : Continuous r)
    (hc : IsCompact (window_core r 1)) (hp : IsPreconnected (window_core r 1))
    (hs : IsCompact (slab r 1)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a : NForm M 0, ∃ c : ℂ,
      (∫ z in window_core r 1, ‖signal a z - c‖ ^ 2 ∂μ) ≤
        L * ∫ z in slab r 1, field_pair C R (dForm a) (dForm a) z ∂μ := by
  let V := r ⁻¹' Ioo 1 2
  have ho : IsOpen V := isOpen_Ioo.preimage hr
  let E := fun a : NForm M 0 => ∫ z in slab r 1, field_pair C R (dForm a) (dForm a) z ∂μ
  have he (a : NForm M 0) : 0 ≤ E a := integral_nonneg (field_nonneg C ρ R h _)
  refine complex_patch μ (window_core r 1) hc hp signal E he (signal_cont C ρ h.1) ?_
  intro p hp'
  have hpV : p ∈ V := ⟨by linarith [hp'.1], by linarith [hp'.2]⟩
  obtain ⟨U,hU,hu,hk,hkV,L,hL,hpL⟩ := open_energy C ρ R μ h hv V ho p hpV
  refine ⟨U,hU,hu,hk,L,hL,fun a => ?_⟩
  obtain ⟨c,hc⟩ := hpL a
  refine ⟨c,hc.trans (mul_le_mul_of_nonneg_left ?_ hL)⟩
  apply setIntegral_mono_set ((field_cont C ρ R h (dForm a) (dForm a)).continuousOn.integrableOn_compact hs)
    (Eventually.of_forall (field_nonneg C ρ R h _))
  filter_upwards with z hz
  exact ⟨(hkV hz).1.le, (hkV hz).2.le.trans (by norm_num)⟩

#print axioms mid_energy
end Knot036.Tail
end
