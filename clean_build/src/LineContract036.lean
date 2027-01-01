import Mathlib.Geometry.Manifold.Algebra.SMul
import LocalPair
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
open Knot036.Chart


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

def lineSweep (e : M ≃ₘ^∞⟮(eu), (eu)⟯ Plane) (p : M × ℝ) : M := e.symm (p.2 • e p.1)
theorem lineSweep_smooth (e : M ≃ₘ^∞⟮(eu), (eu)⟯ Plane) :
    ContMDiff (piH) (eu) ∞ (lineSweep e) := by
  have h : ContMDiff (piH) (eu) ∞ (fun z : M × ℝ => z.2 • e z.1) :=
    contMDiff_snd.smul (e.contMDiff.comp contMDiff_fst)
  exact e.symm.contMDiff.comp h

theorem lineSweep_top (e : M ≃ₘ^∞⟮(eu), (eu)⟯ Plane) (p : M) :
    lineSweep e (p,1) = p := by simp [lineSweep]

theorem lineSweep_base (e : M ≃ₘ^∞⟮(eu), (eu)⟯ Plane) (p : M) :
    lineSweep e (p,0) = e.symm 0 := by simp [lineSweep]

#print axioms lineSweep
#print axioms lineSweep_smooth
#print axioms lineSweep_top
#print axioms lineSweep_base
end Knot036.Tail
end
