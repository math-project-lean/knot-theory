import ViewColour036
import OneChart036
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

variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : Diffeomorph (eu) (eu) M Plane ∞)
  (L : W →L[ℝ] ℂ)
theorem gather_flat_one (s : Plane → NativeOrdered 4 1 W)
    (hs : ContDiffOn ℝ ∞ s univ) :
    ∃ b : NForm M 1, ∀ z, coord e.toPartialDiffeomorph b.val z = view1 L (s z) := by
  obtain ⟨b,hb⟩ := one_chart e.toPartialDiffeomorph rfl (fun z => view1 L (s z))
    ((view1 L).contDiff.comp_contDiffOn hs)
  exact ⟨b,fun z => hb z (mem_univ _)⟩
theorem gather_flat_two (s : Plane → W × NativeAlternating 4 2 W)
    (hs : ContDiffOn ℝ ∞ s univ) :
    ∃ b : NForm M 2, ∀ z, coord e.toPartialDiffeomorph b.val z = view2 L (s z).2 := by
  obtain ⟨b,hb⟩ := one_chart e.toPartialDiffeomorph rfl (fun z => view2 L (s z).2)
    ((view2 L).contDiff.comp_contDiffOn hs.snd)
  exact ⟨b,fun z => hb z (mem_univ _)⟩
theorem gather_flat_zero (s : Plane → W × NativeAlternating 4 2 W)
    (hs : ContDiffOn ℝ ∞ s univ) :
    ∃ b : NForm M 0, ∀ z, coord e.toPartialDiffeomorph b.val z = view0 L (s z).1 := by
  obtain ⟨b,hb⟩ := one_chart e.toPartialDiffeomorph rfl (fun z => view0 L (s z).1)
    ((view0 L).contDiff.comp_contDiffOn hs.fst)
  exact ⟨b,fun z => hb z (mem_univ _)⟩

#print axioms gather_flat_one
#print axioms gather_flat_two
#print axioms gather_flat_zero
end Knot036.Tail
end
