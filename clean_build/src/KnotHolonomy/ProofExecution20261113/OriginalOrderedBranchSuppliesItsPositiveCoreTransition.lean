import KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchHasItsPositiveCoreNormalMatrix
import KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchProvidesBothPositiveCenterFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientLocalRegularity
open CompletionOrientedNormalFrame OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle
open OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open OriginalOrderedBranchHasItsPositiveCoreNormalMatrix OriginalOrderedBranchProvidesBothPositiveCenterFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchSuppliesItsPositiveCoreTransition

theorem the_actual_ordered_branch_supplies_a_positive_core_transition :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let v := fun u z : ℂ => mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (u,0) (0,z)
    let a := Completion.surfaceCore d (p 0)
    ∃ B : ℂ → ℂ →L[ℝ] ℂ,
      (∀ u z, B u z = Complex.orthonormalBasisOneI.repr.symm
        (normalCoordinates d a (Completion.surfaceCore d (p u))
          (coreNormalTransport d (p u) ((compactTangentImage d (p u)).mkQ (v u z))))) ∧
      0 < (B 0).det ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ c.target ∧ p u ∈ goodCorePatch d a ∧
        g (u,0) = globalProperTransform d (p u) ∧ ContDiffAt ℝ ∞ B u ∧ (B u).det ≠ 0 ∧
        ∀ z, normalVector d a (Completion.surfaceCore d (p u))
          (Complex.orthonormalBasisOneI.repr (B u z)) =
            coreNormalTransport d (p u) ((compactTangentImage d (p u)).mkQ (v u z)) ∧
          (B u z = 0 ↔ z = 0) := by
  intro K d y b G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro c p g v a
  obtain ⟨B,hB,_,hpositive,hnear⟩ :=
    the_same_ordered_branch_has_its_positive_core_normal_matrix d y b
  obtain ⟨t,ht,hn,_⟩ := the_ordered_branch_provides_both_positive_center_frames d y b
  exact ⟨B,hB,hpositive t ht hn,hnear⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let v := fun u z : ℂ => mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (u,0) (0,z)
    let a := Completion.surfaceCore d (p 0)
    ∃ B : ℂ → ℂ →L[ℝ] ℂ,
      (∀ u z, B u z = Complex.orthonormalBasisOneI.repr.symm
        (normalCoordinates d a (Completion.surfaceCore d (p u))
          (coreNormalTransport d (p u) ((compactTangentImage d (p u)).mkQ (v u z))))) ∧
      0 < (B 0).det ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ c.target ∧ p u ∈ goodCorePatch d a ∧
        g (u,0) = globalProperTransform d (p u) ∧ ContDiffAt ℝ ∞ B u ∧ (B u).det ≠ 0 ∧
        ∀ z, normalVector d a (Completion.surfaceCore d (p u))
          (Complex.orthonormalBasisOneI.repr (B u z)) =
            coreNormalTransport d (p u) ((compactTangentImage d (p u)).mkQ (v u z)) ∧
          (B u z = 0 ↔ z = 0) := the_actual_ordered_branch_supplies_a_positive_core_transition

end KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchSuppliesItsPositiveCoreTransition
