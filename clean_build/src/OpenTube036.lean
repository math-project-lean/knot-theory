import KnotHolonomy.ContractRevision20261110.SourceOpenInclusionSmooth001
import Mathlib.Geometry.Manifold.Instances.Real
import LocalPair

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart

open scoped Matrix Kronecker


open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261110 SourceOpenInclusionSmooth001
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)

local notation "H" => EuclideanHalfSpace 4
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold Ih ∞ M] [IsManifold Ih ∞ N]

theorem tube_hop {B : Type*} [TopologicalSpace B] [ChartedSpace Plane B]
    {U : TopologicalSpace.Opens M} {V W : TopologicalSpace.Opens N}
    (I : PartialDiffeomorph I₄ Ih Plane M ∞) (D : Diffeomorph Ih Ih (↥U) (↥V) ∞)
    (E : Diffeomorph I₄ Ih B (↥W) ∞) (a : U) (b : B) :
    ∃ F : PartialDiffeomorph I₄ I₄ Plane B ∞, ∀ z ∈ I.source, ∀ y : U, I z = y.val →
      ∀ t : B, (D y).val = (E t).val → z ∈ F.source ∧ F z = t := by
  let e := openInclusionPartialDiffeomorph Ih U a
  let g := openInclusionPartialDiffeomorph Ih V (D a)
  let h := openInclusionPartialDiffeomorph Ih W (E b)
  let L := I.trans e.symm
  let R := (L.trans D.toPartialDiffeomorph).trans g
  let F := (R.trans h.symm).trans E.symm.toPartialDiffeomorph
  refine ⟨F,?_⟩
  intro z hz y hy t ht
  have h₁ : z ∈ L.source := by
    change z ∈ I.source ∧ I z ∈ e.target
    rw [hy,show e.target = (U : Set M) from openInclusionPartialDiffeomorph_target Ih U a]
    exact ⟨hz,y.property⟩
  have h₂ : L z = y := by
    change e.symm (I z) = y
    rw [hy]
    exact openInclusionPartialDiffeomorph_inverse Ih U a y
  have h₃ : z ∈ R.source := by
    change (z ∈ L.source ∧ L z ∈ univ) ∧ D (L z) ∈ g.source
    rw [show g.source = univ from openInclusionPartialDiffeomorph_source Ih V (D a)]
    exact ⟨⟨h₁,trivial⟩,trivial⟩
  have h₄ : R z = (E t).val := by
    change g (D (L z)) = (E t).val
    rw [h₂]
    exact (openInclusionPartialDiffeomorph_apply Ih V (D a) (D y)).trans ht
  constructor
  · change (z ∈ R.source ∧ R z ∈ h.target) ∧ _ ∈ univ
    rw [h₄,show h.target = (W : Set N) from openInclusionPartialDiffeomorph_target Ih W (E b)]
    exact ⟨⟨h₃,(E t).property⟩,trivial⟩
  · change E.symm (h.symm (R z)) = t
    rw [h₄,show h.symm (E t).val = E t from openInclusionPartialDiffeomorph_inverse Ih W (E b) (E t)]
    exact E.symm_apply_apply _
#print axioms tube_hop
end Knot036.Chart
end
