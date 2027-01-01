import StreamEnd036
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
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
  [MeasurableSpace M] (μ : Measure M)
def tame_bound (r : M → ℝ) (e : Dr) (γ : ℝ) : Prop :=
  ∀ a : NForm M 2, tame_primitive e γ a → polar C R a 1 → Integrable (cross C ρ a a) μ →
    ∃ b : NForm M 1, dForm b = a ∧ quadratic_mass C R μ r b

def cylinder_end (r H : M → ℝ) (e : Dr) (γ : ℝ) : Prop :=
  core_cuts C ρ R μ r ∧ Continuous H ∧ (∀ p, 0 < r p → H p = r p) ∧
    tilt_control C R μ H ∧ tame_bound C ρ R μ r e γ

theorem cylinder_steady (r H : M → ℝ) (e : Dr) (γ : ℝ) (h : cylinder_end C ρ R μ r H e γ)
    (ha : ∀ a : NForm M 1, dForm a = 0 → tame_primitive e γ a) :
    steady_end C ρ R μ r H := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun a hd => ?_⟩
  obtain ⟨b,hb,_⟩ := ha a hd
  exact ⟨b,hb⟩

#print axioms tame_bound
#print axioms cylinder_end
#print axioms cylinder_steady
end Knot036.Tail
end
