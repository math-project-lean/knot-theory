import FormFace036
import P053RefinedSignedCore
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
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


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

open P037OrientedCharts
open P037OrientedGeometry
variable {ι : Type u} (C : ι → Patch M)
    (A : CalibrationData (eu) C)
    (f : ι → Plane → ℝ)
    (h : ∀ i (p : (C i).source), A.sign i p = f i (C i p))
include h in
theorem oriented_over (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    ∃ b : Bool, (C i).symm z ∈ (P037OrientedGeometry.charts (eu) C A (i,b)).source ∧
      signValue b = f i z := by
  let p : (C i).source := ⟨(C i).symm z,(C i).toPartialEquiv.map_target hz⟩
  have he : A.sign i p = f i z := by
    rw [h]
    exact congrArg (f i) ((C i).toPartialEquiv.right_inv hz)
  obtain ⟨b,hb⟩ : ∃ b : Bool, signValue b = A.sign i p := by
    have ht := A.square i p
    rcases sq_eq_one_iff.mp ht with hh|hh
    · exact ⟨true,hh.symm⟩
    · exact ⟨false,hh.symm⟩
  refine ⟨b,?_,hb.trans he⟩
  rw [P037OrientedGeometry.charts,refinedChart_source]
  exact ⟨p,hb.symm,rfl⟩

theorem sign_abs (b : Bool) : |signValue b| = 1 := by
  cases b <;> simp [signValue]

#print axioms oriented_over
#print axioms sign_abs
end Knot036.Tail
end
