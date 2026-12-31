import KnotHolonomy.ProofExecution20261113.OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalDifferenceTransfersTheSquareIntegrableQuadraticRows

theorem the_actual_flat_comparison_inherits_square_integrable_commutators_from_one_bounded_difference :
  ∀ (K : Representative) (ν : ℕ) (A B C : SmoothConnection K),
    let μ := patchedConeMeasure K (ν : ℝ)
    let a := fun p => formRows ν A p - formRows ν B p
    let b := fun p => formRows ν C p - formRows ν B p
    let d := fun p => formRows ν A p - formRows ν C p
    MemLp a 2 μ → MemLp d 2 μ → MemLp (quadraticRows ν A C) 2 μ →
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ p ∂μ, ‖a p‖ ≤ M) →
    MemLp b 2 μ ∧ MemLp (quadraticRows ν A B) 2 μ ∧ MemLp (quadraticRows ν C B) 2 μ ∧
    (MemLp (spatialRows ν A) 2 μ →
      MemLp (fun p => spatialRows ν A p - quadraticRows ν A B p) 2 μ ∧
      MemLp (fun p => -quadraticRows ν C B p) 2 μ) := by
  intro K ν A B C μ a b d ha hd hAC M _hM hbound
  obtain ⟨Q, _, hQ⟩ :=
    one_fixed_continuous_bilinear_map_on_physical_rows_reads_the_actual_commutator
  have haTop : MemLp a ⊤ μ := memLp_top_of_bound ha.aestronglyMeasurable M hbound
  have haa : MemLp (fun p => Q (a p) (a p)) 2 μ := Q.memLp_of_bilin 2 haTop ha
  have had : MemLp (fun p => Q (a p) (d p)) 2 μ := Q.memLp_of_bilin 2 haTop hd
  have hda : MemLp (fun p => Q (d p) (a p)) 2 μ := Q.memLp_of_bilin 2 hd haTop
  have hb : b = a - d := by
    funext p
    change formRows ν C p - formRows ν B p =
      (formRows ν A p - formRows ν B p) - (formRows ν A p - formRows ν C p)
    abel
  have hAB : MemLp (quadraticRows ν A B) 2 μ := by
    have he : (fun p => Q (a p) (a p)) = quadraticRows ν A B := funext (hQ K ν A B)
    exact he ▸ haa
  have hCB : MemLp (quadraticRows ν C B) 2 μ := by
    have he : quadraticRows ν C B = fun p =>
        Q (a p) (a p) - Q (a p) (d p) - Q (d p) (a p) + quadraticRows ν A C p := by
      funext p
      have heCB : Q (b p) (b p) = quadraticRows ν C B p := hQ K ν C B p
      have heAC : Q (d p) (d p) = quadraticRows ν A C p := hQ K ν A C p
      rw [← heCB, ← heAC, hb]
      simp only [Pi.sub_apply, map_sub, _root_.sub_apply]
      abel
    rw [he]
    exact ((haa.sub had).sub hda).add hAC
  refine ⟨hb.symm ▸ ha.sub hd, hAB, hCB, ?_⟩
  intro hF
  exact ⟨hF.sub hAB, hCB.neg⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalDifferenceTransfersTheSquareIntegrableQuadraticRows
