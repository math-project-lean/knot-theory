import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualChartPairTransition
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {X E F : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def convertChartModel (J : E ≃L[ℝ] F) (e : OpenPartialHomeomorph X E) : OpenPartialHomeomorph X F :=
  e.trans J.toHomeomorph.toOpenPartialHomeomorph

theorem convertChartModel_apply (J : E ≃L[ℝ] F) (e : OpenPartialHomeomorph X E) (p : X) :
    convertChartModel J e p = J (e p) := rfl

theorem convertChartModel_overlap (J : E ≃L[ℝ] F) (e f : OpenPartialHomeomorph X E) (u : F) :
    actualRelativeChartOverlap (convertChartModel J e) (convertChartModel J f) u =
      J (actualRelativeChartOverlap e f (J.symm u)) := rfl

/-- A single, fixed linear coordinate replacement of the whole atlas (for
example the native tangent-normal splitting read in Euclidean 4-space) does
not change the determinant of any actual overlap derivative. -/
theorem convertChartModel_overlap_det (J : E ≃L[ℝ] F) (e f : OpenPartialHomeomorph X E)
    (p : X) (d : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p)) :
    DifferentiableAt ℝ (actualRelativeChartOverlap (convertChartModel J e) (convertChartModel J f))
      (convertChartModel J e p) ∧
    (fderiv ℝ (actualRelativeChartOverlap (convertChartModel J e) (convertChartModel J f))
      (convertChartModel J e p)).det = (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det := by
  let g := actualRelativeChartOverlap e f
  have ep : J.symm (J (e p)) = e p := J.symm_apply_apply _
  have dg : HasFDerivAt g (fderiv ℝ g (e p)) (J.symm (J (e p))) := ep.symm ▸ d.hasFDerivAt
  have h := (J.toContinuousLinearMap.hasFDerivAt.comp _
    (dg.comp (J (e p)) J.symm.toContinuousLinearMap.hasFDerivAt))
  have q := h
  change HasFDerivAt (actualRelativeChartOverlap (convertChartModel J e) (convertChartModel J f)) _
    (convertChartModel J e p) at q
  refine ⟨q.differentiableAt,?_⟩
  rw [q.fderiv]
  change LinearMap.det (J.toLinearMap.comp ((fderiv ℝ g (e p)).toLinearMap.comp J.symm.toLinearMap)) =
    LinearMap.det (fderiv ℝ g (e p)).toLinearMap
  exact LinearMap.det_conj _ J.toLinearEquiv

#print axioms convertChartModel_overlap_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
