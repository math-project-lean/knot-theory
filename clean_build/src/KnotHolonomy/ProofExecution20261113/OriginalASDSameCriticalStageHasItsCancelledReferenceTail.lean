import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCriticalCoreHasItsActualMatrixCancellation
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualCombinedTailCancellation

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameCriticalStageHasItsCancelledReferenceTail

universe u

private theorem gradient_eq_of_family_eq {K : Representative} {ν : ℕ}
    {F G : FloerPerturbations.WeightedFamily K} (h : F = G)
    (V : CobordismPerturbations.SmoothGradientOutput ν G) :
    ((h.symm ▸ V : CobordismPerturbations.SmoothGradientOutput ν F)).gradient = V.gradient := by
  cases h
  rfl


theorem the_same_original_critical_stage_has_its_cancelled_reference_tail :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega)
      (P : CobordismPerturbations.Data K)
      (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (P.family side)),
      S.GeometryConditions → P.CutoffConditions →
      (∀ side : Bool,
        let Kb := ASDGeometry.endKnot (K := K) side
        ∃ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0)
          (A : FloerPerturbations.SmoothConnection Kb)
          (B : FloerGeometricContracts.BoundaryRealizationData Kb ν ell hn A k)
          (Gd : FloerCriticalContracts.BoundaryGradientOutput Kb ν ell hn A k B)
          (T : FloerCriticalContracts.TotalGradientOutput Kb ν ell hn A k B)
          (N : FloerCriticalContracts.NativePerturbationRealizationOutput Kb ν ell hn A k B Gd)
          (_normalization : FloerCriticalContracts.NativeFlowNormalizationOutput Kb ν ell hn A k B Gd T)
          (hFamily : B.family = P.family side)
          (c : FloerGeometricContracts.Core Kb ν ell hn A k),
          FloerGeometricContracts.coreConnection A c.val = S.boundary side ∧
          CobordismPerturbations.SmoothGradientBoundaryAgreement Kb ν ell hn A k B Gd N
            (hFamily.symm ▸ V side) ∧
          HasFDerivAt (𝕜 := ℝ)
            (FloerCriticalContracts.imoriFunctional Kb ν ell hn A k B (P.fixed side))
            0 (FloerGeometricContracts.coreToBanach Kb ν ell hn A k c)) →
      let G := S.completion
      let E := S.bundle
      letI := G.ambientCharts
      letI := G.ambientManifold
      ∀ (R0 : CobordismPerturbations.EndRestrictionOutput S S.reference.val.val)
        (W0 : ASDClosedGraph.TwoForm E),
        (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
          R0.connection side r hr = S.boundary side) →
        CobordismPerturbations.LiftRepresents S P V S.reference.val.val R0 W0 →
        ∃ F0 : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val F0 ∧
          (∀ U : ASDClosedGraph.TwoForm E,
            ASDClosedGraph.CurvatureRepresents E S.reference.val.val U → U = F0) ∧
          let tail : Set (ASDGeometry.Complement G) := fun q =>
            ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 3 ≤ p.2.val ∧
              ∃ hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
                q = ASDGeometry.endPoint G side p hp
          ∀ q ∈ tail, ASDClosedGraph.selfDualPart E S.metricData.metric (F0 + W0) q = 0 := by
  intro K d ν omega S P V hGeometry hCutoff hCritical G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro R0 W0 hRestriction hLift
  obtain ⟨F0, hF0, hUnique, _⟩ :=
    OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature.the_original_perturbed_reference_has_its_actual_spatial_end_curvature S hGeometry
  refine ⟨F0, hF0, hUnique, ?_⟩
  intro tail q hq
  obtain ⟨side, p, hr, hp, rfl⟩ := hq
  refine
    OriginalASDPerturbedReferenceHasItsActualCombinedTailCancellation.the_original_perturbed_reference_has_its_actual_combined_tail_cancellation
      S P V hGeometry hCutoff ?_ F0 W0 R0 hF0 hRestriction hLift side p hr hp
  intro boundarySide b i
  obtain ⟨ell, k, hn, A, B, Gd, T, N, hNormalization, hFamily, c,
    hBoundary, hAgreement, hDerivative⟩ := hCritical boundarySide
  have hRows :=
    OriginalBoundaryCriticalCoreHasItsActualMatrixCancellation.the_original_boundary_critical_core_has_its_actual_matrix_cancellation
      (ASDGeometry.endKnot (K := K) boundarySide) ν ell hn A k B Gd T N
      (hFamily.symm ▸ V boundarySide) hNormalization hAgreement
      (P.fixed boundarySide) c hDerivative
  simpa only [gradient_eq_of_family_eq hFamily (V boundarySide), hBoundary] using hRows.2 b i


#print axioms the_same_original_critical_stage_has_its_cancelled_reference_tail
end KnotHolonomy.ProofExecution20261113.OriginalASDSameCriticalStageHasItsCancelledReferenceTail

