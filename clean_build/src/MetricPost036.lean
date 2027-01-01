import MetricDen036
import Velocity036
import Walk036
import FormFace036
import CapFrames036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open SC01
open Manifold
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

def natural_frames (G : M → Metric4) : Prop :=
  ∀ i z, z ∈ (C i).target → ∀ j k,
    G ((C i).symm z) (vel (eu) (eu) (C i).symm z (frameVector (R i z) j))
      (vel (eu) (eu) (C i).symm z (frameVector (R i z) k)) =
      if j = k then 1 else 0

def product_metric (e : Dr) (G : M → Metric4) (g : Y → metricV) : Prop :=
  ∀ p ∈ e.source, ∀ v w : V × ℝ,
    G (e p) (vel (yvP) (eu) e p v) (vel (yvP) (eu) e p w) =
      realProductForm (g p.1) v w

def straight_end (e : Dr) : Prop :=
  ∃ (G : M → Metric4) (g : Y → metricV), natural_frames C R G ∧ product_metric e G g

theorem real_post_metric [IsManifold (yv) ∞ Y] {U : TopologicalSpace.Opens ℝ}
    (hu : (0:ℝ) ∈ U) (c : PartialDiffeomorph (yvP) (eu) (Y × U) M ∞)
    (G : M → Metric4) (g : Y → metricV)
    (hc : c.source = univ) (h : ∀ p, ∀ v w : V × ℝ,
      G (c p) (vel (yvP) (eu) c p v) (vel (yvP) (eu) c p w) = realProductForm (g p.1) v w) :
    product_metric (realCollar hu c) G g := by
  let a := realTimeChart (V:=V) Y U hu
  intro p hp v w
  have ha : p ∈ a.source := hp.1
  have hb : a p ∈ c.source := by rw [hc]; exact mem_univ _
  have he : vel (yvP) (yvP) a.symm (a p) = ContinuousLinearMap.id ℝ (V × ℝ) :=
    productOpenInclusion_derivative (yv) U ⟨0,hu⟩ (a p)
  have hid (v : V × ℝ) : vel (yvP) (yvP) a p v = v := by
    have hh := vel_left (yvP) (yvP) a ha v
    rw [he] at hh
    exact hh
  have hd : vel (yvP) (eu) (realCollar hu c) p =
      (vel (yvP) (eu) c (a p)).comp (vel (yvP) (yvP) a p) :=
    vel_comp (yvP) (yvP) (eu) (c.mdifferentiableAt (by simp) hb) (a.mdifferentiableAt (by simp) ha)
  rw [hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hid,hid]
  exact h (a p) v w

#print axioms natural_frames
#print axioms product_metric
#print axioms straight_end
#print axioms real_post_metric
end Knot036.Tail
end
