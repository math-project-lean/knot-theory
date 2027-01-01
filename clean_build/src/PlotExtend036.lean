import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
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

theorem range_cut {U : Set Plane} (h : IsOpen U) {z : Plane} (hz : z ∈ U) :
    ∃ f : Plane → Plane, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ U) ∧ f =ᶠ[𝓝 z] id := by
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (h.mem_nhds hz)
  let b : ContDiffBump z := ⟨r/4,r/2,by linarith,by linarith⟩
  let f := fun x => b x • x + (1-b x) • z
  refine ⟨f,(b.contDiff.smul contDiff_id).add
    ((contDiff_const.sub b.contDiff).smul contDiff_const),?_,?_⟩
  · intro x
    by_cases hx : x ∈ Metric.ball z r
    · exact hU (convex_ball z r hx (Metric.mem_ball_self hr) b.nonneg (sub_nonneg.mpr b.le_one)
        (add_sub_cancel _ _))
    have hx' : b.rOut ≤ dist x z := by
      change r/2 ≤ _
      have hu := le_of_not_gt (mt Metric.mem_ball.mpr hx)
      linarith
    simpa [f,b.zero_of_le_dist hx'] using hz
  filter_upwards [Metric.closedBall_mem_nhds z b.rIn_pos] with y hy
  simp [f,b.one_of_mem_closedBall hy]

theorem plot_extend {f : Plane → M} {U : Set Plane} (h : IsOpen U)
    (hf : ContMDiffOn (eu) (eu) ∞ f U) {z : Plane} (hz : z ∈ U) :
    ∃ g : Plane → M, ContMDiff (eu) (eu) ∞ g ∧ g =ᶠ[𝓝 z] f := by
  obtain ⟨r,hr,hi,he⟩ := range_cut h hz
  refine ⟨f ∘ r,?_,he.fun_comp f⟩
  intro x
  exact (hf.contMDiffAt (h.mem_nhds (hi x))).comp x hr.contMDiff.contMDiffAt

#print axioms range_cut
#print axioms plot_extend
end Knot036.Tail
end
