import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryInverseSmallWindow

noncomputable section
open Set Filter Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDMeasuredPRO002ActualOrdinaryInverseSmallWindow
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryRetainedNormalizedCells
universe u

/-- Choose the actual normalized ordinary chart once, then shrink only its
open coordinate neighborhood to the prescribed inverse-Gram tolerance. The
original affine map, its derivative, the actual metric and orientation are
preserved. Every later compact cell lying in this neighborhood inherits the
same bound; no new chart or principal coefficient is selected after the
finite body refinement. -/
theorem same_original_ordinary_point_supplies_its_retained_inverse_small_cell
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (anchor : ASDGeometry.Complement S.completion) (delta : ℝ), 0 < delta →
    ∃ L : Model 4 ≃L[ℝ] Model 4,
    let c := extChartAt (𝓡 4) anchor
    let coord := fun x : Model 4 => c anchor + L x
    let qMap := fun x : Model 4 => c.symm (coord x)
    let U := coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
    let dir := fun (x : Model 4) (i : Fin 4) =>
      mfderiv (𝓡 4) (𝓡 4) qMap x (EuclideanSpace.single i 1)
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
      S.metricData.metric.tensor (qMap x) (dir x i) (dir x j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
      (ASDGeometry.tangentCoordinates S.completion (qMap x) (dir x j)).ofLp i
    qMap 0 = anchor ∧ gram 0 = 1 ∧
    ∃ Uhat : Set (Model 4),
      IsOpen Uhat ∧ (0 : Model 4) ∈ Uhat ∧ IsCompact (closure Uhat) ∧
      closure Uhat ⊆ U ∧ closure Uhat ⊆ physicalOpenBox ∧
      ContDiffOn ℝ ∞ gram Uhat ∧
      (∀ x ∈ Uhat, coord x ∈ c.target) ∧
      ∀ x ∈ closure Uhat,
        (gram x).PosDef ∧ ‖gram x - 1‖ < delta ∧
        (∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j - (gram x)⁻¹ i j| < delta) ∧
        ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap x) *
          Matrix.det (frameMat x) = Real.sqrt (Matrix.det (gram x)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro anchor delta hDelta
  obtain ⟨L,hCenter,hGramZero,Ubase,hUbase,hZero,hCompact,hChart,hBox,hGram,hData⟩ :=
    same_original_ordinary_point_has_its_positive_normalized_physical_cell
      S hGeom anchor delta hDelta
  refine ⟨L,?_⟩
  intro c coord qMap U dir gram frameMat
  obtain ⟨Uhat,hUhat,hZeroHat,hCompactHat,hClosure,hInverse⟩ :=
    same_given_normalized_ordinary_gram_has_a_smaller_inverse_entry_window
      gram Ubase hUbase hZero hGram.continuousOn hGramZero delta hDelta
  have hBaseClosure : closure Uhat ⊆ closure Ubase := hClosure.trans subset_closure
  have hHatBase : Uhat ⊆ Ubase := subset_closure.trans hClosure
  refine ⟨hCenter,hGramZero,Uhat,hUhat,hZeroHat,hCompactHat,
    hBaseClosure.trans hChart,hBaseClosure.trans hBox,hGram.mono hHatBase,?_,?_⟩
  · intro x hx
    exact (hChart (hBaseClosure (subset_closure hx))).1
  · intro x hx
    obtain ⟨hPos,hNorm,hOrientation⟩ := hData x (hBaseClosure hx)
    exact ⟨hPos,hNorm,hInverse x hx,hOrientation⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryRetainedNormalizedCells

end
