import RaySwing036
import K036GapIncoming
import K036GapOutgoing
import GrowthFromZero036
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
theorem tame_temporal (h : collared e γ r) (a : NForm M 2) (ha : tame_primitive e γ a) :
    ∃ b : NForm M 1, dForm b = a ∧ temporal_zero e γ r b := by
  obtain ⟨b,hb,v,hv,hsw⟩ := ha
  refine ⟨b,hb,?_⟩
  intro p s hp ht
  obtain ⟨y,g,f,w,hg,hf,hp',he,hw⟩ := ray_plot e r h p s hp ht
  rw [← hw b,hsw g 0 hg.contMDiffAt,ray_swing e r h a y g f hg hf hp' he,
    ray_cap e r h v hv y g f hg hf hp' he,zero_add]
  rfl

theorem cylinder_tame (H : M → ℝ) (hd : cylinder_data (γ:=γ) C ρ R e r μ H) :
    tame_bound C ρ R μ r e γ := by
  obtain ⟨h,hs,hb,hv,hk,_,_,he⟩ := hd
  intro a ha hp hi
  obtain ⟨b,rfl,h0⟩ := tame_temporal e r h a ha
  exact ⟨b,rfl,growth_from_zero C ρ R e r μ h hs hb hv hk H he b h0 hp hi⟩
#print axioms tame_temporal
#print axioms cylinder_tame
end Knot036.Tail
end
