import PrismEquation036
import SwingCover036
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

theorem read_swing {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (a : NForm M (k+1)) (b : NForm M k)
    (hb : ∀ c : Patch M, ∀ z ∈ c.target, coord c b.val z = swing H a c.symm z)
    (g : Plane → M) (x : Plane) (hg : ContMDiffAt (eu) (eu) ∞ g x) :
    face g b.val x = swing H a g x := by
  let c := mainPatch (g x)
  have hc : g x ∈ c.source := mem_chart_source Plane _
  have hx := c.toPartialEquiv.map_source hc
  have hd : DifferentiableAt ℝ (c ∘ g) x :=
    (contMDiffAt_iff_contDiffAt.mp ((c.contMDiffOn.contMDiffAt
      (c.open_source.mem_nhds hc)).comp x hg)).differentiableAt (by simp)
  rw [coord_pull c g b.val x hg hc,hb c _ hx]
  refine (swing_pull hH a c.open_target c.symm.contMDiffOn (c ∘ g) x hd hx).symm.trans ?_
  apply swing_germ
  filter_upwards [hg.continuousAt (c.open_source.mem_nhds hc)] with y hy
  exact c.toPartialEquiv.left_inv hy

theorem local_swing_d {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (a : NForm M (k+1)) (ha : dForm a = 0)
    (c : Patch M) (x : Plane) (hx : x ∈ c.target) :
    extDeriv (swing H a c.symm) x = face (fun y => H (c.symm y,1)) a.val x -
      face (fun y => H (c.symm y,0)) a.val x := by
  obtain ⟨g,hg,he⟩ := plot_extend c.open_target c.symm.contMDiffOn hx
  have hs : swing H a g =ᶠ[𝓝 x] swing H a c.symm :=
    (eventually_eventually_nhds.mpr he).mono fun _ h => swing_germ H a h
  rw [← hs.extDeriv_eq,chart_swing_d hH a ha hg]
  exact congrArg₂ (· - ·) (face_germ (he.fun_comp (fun p => H (p,1))) a.val)
    (face_germ (he.fun_comp (fun p => H (p,0))) a.val)

#print axioms read_swing
#print axioms local_swing_d
end Knot036.Tail
end
