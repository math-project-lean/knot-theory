import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartTaylor
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The original boundary defining function has derivative exactly one along
an actual normalized native integral curve, including one-sided times. -/
theorem actualDefiner_derivative_along_inward_curve (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (γ : ℝ → CapFilledCarrier x d n) (s : Set ℝ) (t : ℝ),
      γ t ∈ actualPositiveSpeedRegion x d n hn →
      HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I γ s t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ t))) →
      HasDerivWithinAt (actualBoundaryDefiningCandidate x d n hn ∘ γ) 1 s t := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro γ s t ht hγ
  let r := actualBoundaryDefiningCandidate x d n hn
  let X := actualNormalizedInwardVector x d n hn (γ t)
  let L : TangentSpace I (γ t) →L[ℝ] ℝ :=
    (tangentSpaceCastModel (modelWithCornersSelf ℝ ℝ) (r (γ t))).toContinuousLinearMap.comp
      (mfderiv I (modelWithCornersSelf ℝ ℝ) r (γ t))
  have hr : HasMFDerivAt I (modelWithCornersSelf ℝ ℝ) r (γ t) L :=
    ((actualBoundaryDefiningCandidate_smooth x d n hn).contMDiffAt.mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivAt
  have hL : L X = 1 := actualNormalizedInwardVector_unit_speed x d n hn (γ t) ht
  have hD : L.comp (ContinuousLinearMap.toSpanSingleton ℝ X) =
      ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) := by
    rw [ContinuousLinearMap.comp_toSpanSingleton,hL]
  have hc : HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ)
      (r ∘ γ) s t (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) := by
    have hh := hr.comp_hasMFDerivWithinAt t hγ
    exact Eq.mp (congrArg (fun D => HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) (r ∘ γ) s t D) hD) hh
  have hF : HasFDerivWithinAt (r ∘ γ) (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) s t :=
    hc.hasFDerivWithinAt
  simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hF.hasDerivWithinAt

#print axioms actualDefiner_derivative_along_inward_curve
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
