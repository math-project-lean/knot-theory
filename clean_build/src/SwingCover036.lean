import Swing036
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

theorem swing_local {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (a : NForm M (k+1)) {U : Set Plane} (hU : IsOpen U) {f : Plane → M}
    (hf : ContMDiffOn (eu) (eu) ∞ f U) :
    ContDiffOn ℝ ∞ (swing H a f) U := by
  intro x hx
  obtain ⟨g,hg,he⟩ := plot_extend hU hf hx
  have hs : swing H a f =ᶠ[𝓝 x] swing H a g :=
    (eventually_eventually_nhds.mpr he).mono fun y h => swing_germ H a (show g =ᶠ[𝓝 y] f from h).symm
  exact ((swing_smooth hH a hg).contDiffAt.congr_of_eventuallyEq hs).contDiffWithinAt

theorem swing_pull {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (a : NForm M (k+1)) {U : Set Plane} (hU : IsOpen U) {f : Plane → M}
    (hf : ContMDiffOn (eu) (eu) ∞ f U) (g : Plane → Plane)
    (x : Plane) (hg : DifferentiableAt ℝ g x) (hx : g x ∈ U) :
    swing H a (f ∘ g) x =
      (swing H a f (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  obtain ⟨r,hr,he⟩ := plot_extend hU hf hx
  rw [← swing_germ H a he, ← swing_comp hH a hr g x hg]
  exact swing_germ H a (he.symm.comp_tendsto hg.continuousAt)

theorem glue_swing {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (a : NForm M (k+1)) :
    ∃ b : NForm M k, ∀ (c : Patch M) (x : Plane), x ∈ c.target →
      coord c b.val x = swing H a c.symm x := by
  have hc (q : M) : ∃ c : Patch M, q ∈ c.source := ⟨mainPatch q,mem_chart_source Plane q⟩
  have ht (c d : Patch M) :
      let e := c.symm.trans d
      ∀ z ∈ e.source,
        (swing H a d.symm (e z)).compContinuousLinearMap (fderiv ℝ e z) =
        swing H a c.symm z := by
    intro e z hz
    have hd : DifferentiableAt ℝ e z :=
      (contMDiffAt_iff_contDiffAt.mp (e.contMDiffOn.contMDiffAt
        (e.open_source.mem_nhds hz))).differentiableAt (by simp)
    rw [← swing_pull hH a d.open_target d.symm.contMDiffOn e z hd
      (d.toPartialEquiv.map_source hz.2)]
    apply swing_germ
    filter_upwards [e.open_source.mem_nhds hz] with y hy
    exact d.toPartialEquiv.left_inv hy.2
  obtain ⟨b,hb⟩ := glue_raw id hc (fun c => swing H a c.symm) ht
  refine ⟨⟨b,form_of_cover id hc b ?_⟩,hb⟩
  intro c
  exact (swing_local hH a c.open_target c.symm.contMDiffOn).congr (hb c)

#print axioms swing_local
#print axioms swing_pull
#print axioms glue_swing
end Knot036.Tail
end
