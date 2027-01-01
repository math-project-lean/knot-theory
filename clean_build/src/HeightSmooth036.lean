import OutgoingRetainedCross
import ComplexCapping036
import MapEvaluation036
import NativeComparison036
import FullGreen036
import BoxInteger036
import BoxEvaluation036
import BoxCenter036
import PositiveBox036
import ScalarCohomology036
import PairMaps036
import PositiveSheet036
import GradientCollar036
import PositiveBand036
import NegativeBand036
import SignalBand036
import RadialBand036
import WeakGlobal036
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
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)

theorem log_on_atlas (h : positive_coords C ρ) (f : M → ℝ)
    (hp : ∀ p, 0 < f p)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f ∘ (C i).symm) (C i).target) :
    ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ (fun p => Real.log (f p)) := by
  intro p
  obtain ⟨i,hi⟩ := h.1 p
  have hn := (C i).open_target.mem_nhds ((C i).toPartialEquiv.map_source hi)
  have hs : ContDiffAt ℝ ∞ (fun z => Real.log (f ((C i).symm z))) ((C i) p) :=
    ((hf i).contDiffAt hn).log (hp _).ne'
  apply ((contMDiffAt_iff_contDiffAt.mpr hs).comp p
    ((C i).contMDiffOn.contMDiffAt ((C i).open_source.mem_nhds hi))).congr_of_eventuallyEq
  filter_upwards [(C i).open_source.mem_nhds hi] with x hx
  dsimp only [comp_apply]
  rw [show (C i).symm ((C i) x) = x from (C i).toPartialEquiv.left_inv hx]

theorem axis_gradient (h : collared e γ r) (hs : straight_end C R e)
    (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (hp : 0 < r ((C i).symm z)) :
    (∑ j, gradient C R H i z j ^ 2) = 1 ∧
    vel (eu) (yvP) e.symm ((C i).symm z) (vel (eu) (eu) (C i).symm z
      (∑ j, gradient C R H i z j • frameVector (R i z) j)) = (0,1) := by
  have heq := funext (gradient_collar C R e r h H he i z hz hp)
  rw [heq]
  exact axis_frame C R e r h hs i z hz hp

theorem straight_bands (h : collared e γ r) (hs : straight_end C R e)
    (hk : ∀ t, IsCompact {p | r p ≤ t})
    (H : M → ℝ) (hh : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ H) (he : ∀ p, 0 < r p → H p = r p) :
    has_bands C R r :=
  radial_band C R r H h.2.2.1 hk hh (fun p hp => (he p hp).symm)
    (fun i z hz hp => (axis_gradient C R e r h hs H he i z hz hp).1.le)

#print axioms log_on_atlas
#print axioms axis_gradient
#print axioms straight_bands
end Knot036.Tail
end
