import NaturalLine
import FormFace036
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
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets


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

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℂ)
def view0 : V →L[ℝ] PE 0 :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Plane ℂ (Fin 0)).toContinuousLinearMap.comp L

def view1 : NativeOrdered 4 1 V →L[ℝ] PE 1 :=
  let alt := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane) (F := ℂ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  alt.comp ((ContinuousLinearMap.compL ℝ Plane V ℂ L).comp
    (asLine : NativeOrdered 4 1 V →L[ℝ] Plane →L[ℝ] V))

def view2 : NativeAlternating 4 2 V →L[ℝ] PE 2 :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ Plane V ℂ (Fin 2) L

theorem view0_value (s : V) (u : Fin 0 → Plane) : view0 L s u = L s := rfl
theorem view1_value (s : NativeOrdered 4 1 V) (u : Fin 1 → Plane) :
    view1 L s u = L (s u) := by
  change L (asLine s (u 0)) = _
  rw [asLine_apply]
  have hu : (![u 0] : Fin 1 → Plane) = u := by funext j; fin_cases j; rfl
  rw [hu]

theorem view2_value (s : NativeAlternating 4 2 V) (u : Fin 2 → Plane) :
    view2 L s u = L (s u) := rfl

#print axioms view0
#print axioms view1
#print axioms view2
#print axioms view0_value
#print axioms view1_value
#print axioms view2_value
end Knot036.Tail
end
