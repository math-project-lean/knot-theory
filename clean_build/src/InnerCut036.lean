import StripBound036
import QuadraticDefect036
import SignalRule036
import LinearDefect036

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

/-- The middle half of the unit radial slab. -/
def window_core (r : M → ℝ) (t : ℝ) : Set M :=
  {p | t + 1 / 4 ≤ r p ∧ r p ≤ t + 1 / 4 + 1 / 2}

/-- Oscillation on the middle half is controlled by the energy on the unit slab. -/
def core_oscillation (r : M → ℝ) (a : NForm M 0) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 1 ≤ t → ∃ c : ℂ,
    (∫ p in window_core r t, ‖signal a p - c‖ ^ 2 ∂μ) ≤
      L * ∫ p in slab r t, field_pair C R (dForm a) (dForm a) p ∂μ

/-- A shifted half-width cutoff suffices to force the gradient to vanish
when the oscillation is controlled on the middle half of each slab. -/
theorem core_cut (h : energy_book C ρ R)
    (r : M → ℝ) (hr : Continuous r) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (hc : has_bands C R r) (a : NForm M 0) (hw : weak_div C R μ (dForm a))
    (hb : slab_bound C R μ r (dForm a)) (ho : core_oscillation C R μ r a) :
    dForm a = 0 := by
  obtain ⟨B, hB, hRule⟩ := signal_rule C ρ R μ h r hr hk hc a hw
  obtain ⟨L, hL, hOsc⟩ := ho
  let E := field_pair C R (dForm a) (dForm a)
  have hE : Continuous E := field_cont C ρ R h _ _
  have hEn : ∀ p, 0 ≤ E p := field_nonneg C ρ R h _
  have hFactor : 0 ≤ B / (1 / 2 : ℝ) ^ 2 := div_nonneg hB (sq_nonneg _)
  apply field_zero C ρ R h
  refine slab_cut μ r E hr hk hE hEn ((B / (1 / 2 : ℝ) ^ 2) * L)
    (mul_nonneg hFactor hL) hb ?_
  intro t ht
  obtain ⟨c, hc⟩ := hOsc t ht
  have hSub : {p | r p ≤ t} ⊆ {p | r p ≤ t + 1 / 4} :=
    fun p hp ↦ (show r p ≤ t from hp).trans (by linarith)
  have hInt : IntegrableOn E {p | r p ≤ t + 1 / 4} μ :=
    hE.continuousOn.integrableOn_compact (hk (t + 1 / 4))
  have hMono : (∫ p in {p | r p ≤ t}, E p ∂μ) ≤
      ∫ p in {p | r p ≤ t + 1 / 4}, E p ∂μ :=
    setIntegral_mono_set hInt (Filter.Eventually.of_forall hEn) (Filter.Eventually.of_forall hSub)
  have hCore := hRule (t + 1 / 4) (1 / 2) (by linarith) (by norm_num) c
  calc
    _ ≤ ∫ p in {p | r p ≤ t + 1 / 4}, E p ∂μ := hMono
    _ ≤ (B / (1 / 2 : ℝ) ^ 2) * ∫ p in window_core r t, ‖signal a p - c‖ ^ 2 ∂μ := hCore
    _ ≤ (B / (1 / 2 : ℝ) ^ 2) * (L * ∫ p in slab r t, E p ∂μ) :=
      mul_le_mul_of_nonneg_left hc hFactor
    _ = _ := (mul_assoc _ _ _).symm

#print axioms window_core
#print axioms core_oscillation
#print axioms core_cut

end Knot036.Tail
end
