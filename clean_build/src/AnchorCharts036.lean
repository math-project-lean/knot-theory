import RetainedCone036
import ConeAxes036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261110 SourceOpenInclusionSmooth001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace Plane Y] [ChartedSpace Plane X]

def anchored (n : ℕ) (π₀ : Plane → X) (u : Axis2)
    (e : PartialDiffeomorph I₄ I₄ Plane X ∞) : Prop :=
  axisBase u ∈ e.source ∧ ∀ᶠ z in 𝓝 (axisBase u), π₀ z = e (coneModel n z)

theorem open_post [IsManifold I₄ ∞ X] {V : TopologicalSpace.Opens X}
    (D : Diffeomorph I₄ I₄ Y (↥V) ∞) (y : Y) :
    ∃ e : PartialDiffeomorph I₄ I₄ Y X ∞,
      ∀ z : Y, z ∈ e.source ∧ e z = (D z).val := by
  let G := openInclusionPartialDiffeomorph I₄ V (D y)
  refine ⟨D.toPartialDiffeomorph.trans G, fun z => ⟨?_,?_⟩⟩
  · change z ∈ (Set.univ : Set Y) ∧ D z ∈ G.source
    rw [show G.source = univ from openInclusionPartialDiffeomorph_source I₄ V (D y)]
    exact ⟨trivial,trivial⟩
  · exact openInclusionPartialDiffeomorph_apply I₄ V (D y) (D z)

theorem open_pre [IsManifold I₄ ∞ Y] (U : TopologicalSpace.Opens Y) (y : U)
    (L : PartialDiffeomorph I₄ I₄ Plane Y ∞) :
    ∃ e : PartialDiffeomorph I₄ I₄ Plane (↥U) ∞,
      ∀ z ∈ L.source, ∀ h : L z ∈ U, z ∈ e.source ∧ e z = (⟨L z,h⟩ : U) := by
  let G := openInclusionPartialDiffeomorph I₄ U y
  refine ⟨L.trans G.symm,?_⟩
  intro z hz h
  constructor
  · change z ∈ L.source ∧ L z ∈ G.target
    rw [show G.target = (U : Set Y) from openInclusionPartialDiffeomorph_target I₄ U y]
    exact ⟨hz,h⟩
  · exact openInclusionPartialDiffeomorph_inverse I₄ U y ⟨L z,h⟩

theorem compose_patch [IsManifold I₄ ∞ Y] [IsManifold I₄ ∞ X]
    (U : TopologicalSpace.Opens Y) (y : U) (V : TopologicalSpace.Opens X)
    (D : Diffeomorph I₄ I₄ (↥U) (↥V) ∞) (L : PartialDiffeomorph I₄ I₄ Plane Y ∞) :
    ∃ e : PartialDiffeomorph I₄ I₄ Plane X ∞,
      ∀ z ∈ L.source, ∀ h : L z ∈ U, z ∈ e.source ∧ e z = (D ⟨L z,h⟩).val := by
  obtain ⟨e,he⟩ := open_pre U y L
  obtain ⟨g,hg⟩ := open_post D y
  refine ⟨e.trans g,?_⟩
  intro z hz h
  obtain ⟨hm,hr⟩ := he z hz h
  exact ⟨⟨hm,(hg (e z)).1⟩,(hg (e z)).2.trans (congrArg (fun t => (D t).val) hr)⟩

theorem anchor_value {n : ℕ} {π₀ : Plane → X} {u : Axis2} {e : PartialDiffeomorph I₄ I₄ Plane X ∞}
    (h : anchored n π₀ u e) : π₀ (axisBase u) = e (axisBase u) := by
  have h₁ := h.2.self_of_nhds
  have ha : coneModel n (axisBase u) = axisBase u := by
    rw [coneModel,planeFirst_left,planeLast_base,cone_zero,show axisNorm 0 = 0 from map_zero inclNorm,add_zero]
  exact h₁.trans (congrArg _ ha)
#print axioms anchored
#print axioms open_post
#print axioms open_pre
#print axioms compose_patch
#print axioms anchor_value
end Knot036.Chart
end
