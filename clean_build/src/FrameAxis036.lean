import AxisExpansion036
import AlongMetric036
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
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
local notation "metricV" => (V →L[ℝ] V →L[ℝ] ℝ)

theorem axis_frame (h : collared e γ r) (hs : straight_end C R e)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (hp : 0 < r ((C i).symm z)) :
    let J := (vel (eu) (yvP) e.symm ((C i).symm z)).comp (vel (eu) (eu) (C i).symm z)
    let d := fun j => (J (frameVector (R i z) j)).2
    (∑ j, d j ^ 2) = 1 ∧ J (∑ j, d j • frameVector (R i z) j) = (0,1) := by
  obtain ⟨G,g,hg,hp'⟩ := hs
  have hh := (collar_target e r h _ hp).1
  let J := (vel (eu) (yvP) e.symm ((C i).symm z)).comp (vel (eu) (eu) (C i).symm z)
  have hJ : Surjective J := by
    intro v
    obtain ⟨a,ha⟩ := vel_surj (eu) (yvP) e.symm hh v
    obtain ⟨b,hb⟩ := vel_surj (eu) (eu) (C i).symm hz a
    refine ⟨b,?_⟩
    dsimp only [J,ContinuousLinearMap.comp_apply]
    rw [hb,ha]
  refine axis_expansion (g (e.symm ((C i).symm z)).1) J hJ (R i z) ?_
  intro l k
  exact (along_metric e G g hp' _ hh _ _).symm.trans (hg i z hz l k)

#print axioms axis_frame
end Knot036.Tail
end
