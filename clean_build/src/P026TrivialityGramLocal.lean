import P026TrivialityGramProjection

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
variable {E W X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [TopologicalSpace X]

theorem gramOperator_continuousAt (J : X → E →L[ℝ] W) {x : X}
    (hJ : ContinuousAt J x) : ContinuousAt (fun y => gramOperator (J y)) x :=
  (ContinuousLinearMap.adjoint.continuous.continuousAt.comp hJ).clm_comp hJ

theorem gramLeftInverse_continuousAt (J : X → E →L[ℝ] W) {x : X}
    (hJ : ContinuousAt J x) (hinj : Injective (J x)) :
    ContinuousAt (fun y => gramLeftInverse (J y)) x := by
  obtain ⟨u, hu⟩ := gramOperator_isUnit (J x) hinj
  have hi : ContinuousAt Ring.inverse (gramOperator (J x)) := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have hginv := hi.comp (f := fun y : X => gramOperator (J y))
    (gramOperator_continuousAt J hJ)
  exact hginv.clm_comp (ContinuousLinearMap.adjoint.continuous.continuousAt.comp hJ)

theorem gramProjection_continuousAt (J : X → E →L[ℝ] W) {x : X}
    (hJ : ContinuousAt J x) (hinj : Injective (J x)) :
    ContinuousAt (fun y => gramProjection (J y)) x :=
  hJ.clm_comp (gramLeftInverse_continuousAt J hJ hinj)

#print axioms gramLeftInverse_continuousAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
