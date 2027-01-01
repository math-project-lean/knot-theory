import K036GapIncoming
import K036GapOutgoing
import HeightSmooth036
import SlabSame036
import CylinderEnd036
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

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

variable [CompactSpace Y]
variable [ConnectedSpace Y]

theorem cylinder_spec (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (hv : volume_charts C ρ μ) (hk : ∀ t, IsCompact {p | r p ≤ t}) (hc : PreconnectedSpace M)
    (H : M → ℝ) (hh : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ H) (he : ∀ p, 0 < r p → H p = r p)
    (ht : tilt_control C R μ H ∧ tame_bound C ρ R μ r e γ) :
    cylinder_end C ρ R μ r H e γ :=
  ⟨⟨hb,hv,h.2.2.1,hk,straight_bands C R e r h hs hk H hh he,
    shifted_core C ρ R e r μ h hs hb hv,
    infinite_tail μ r h.2.2.1 (hit_middle e r h) (slab_same C ρ R e r μ h hs hb hv),hc⟩,hh.continuous,he,ht⟩
#print axioms cylinder_spec
end Knot036.Tail
end
