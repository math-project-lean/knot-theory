import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualTranslatedTransition
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual overlap of the two chart objects, at the actual retained point. -/
abbrev actualRelativeChartOverlap (e f : OpenPartialHomeomorph X E) := e.symm.trans f

theorem actualRelativeChartOverlap_source (e f : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source) : e p ∈ (actualRelativeChartOverlap e f).source := by
  refine ⟨e.map_source he,?_⟩
  change e.symm (e p) ∈ f.source
  rw [e.left_inv he]
  exact hf

/-- The actual recentered transition sends each original local class to itself.
The hypotheses are differentiability and positive determinant of the actual
overlap, not a choice of comparison morphism or homology generator. -/
theorem actual_positive_chart_overlap_preserves_class (e f : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hd : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (pos : 0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).toLinearMap)
    (n : ℕ) (dim : Module.finrank ℝ E = n+1) (c : integralLocalHomology (n+1) (0:E)) :
    (eqToHom (congrArg (integralLocalHomology (n+1))
      (actualCenteredOverlap_zero (actualRelativeChartOverlap e f) (e p)))).hom
      ((integralLocalHomologyOpenPartialHomeomorphIso (n+1)
        (actualCenteredOverlap (actualRelativeChartOverlap e f) (e p)) 0
        (actualCenteredOverlap_source_zero _ _ (actualRelativeChartOverlap_source e f p he hf))).hom.hom c) = c :=
  LinearMap.congr_fun (actual_positive_translated_transition_local_id (actualRelativeChartOverlap e f)
    (e p) (actualRelativeChartOverlap_source e f p he hf) hd pos n dim) c

#print axioms actual_positive_chart_overlap_preserves_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
