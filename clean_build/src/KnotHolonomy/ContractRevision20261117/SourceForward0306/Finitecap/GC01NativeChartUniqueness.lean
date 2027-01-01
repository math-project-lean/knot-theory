import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeCurvePushforward
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FlowComparison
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

/-- Uniqueness of actual native inward curves in one actual chart, by a
produced Lipschitz extension of its literal coefficients. No boundaryless
native-manifold theorem and no overlap matching assumption is used. -/
theorem actualNativeCurves_unique_in_chart (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (γ η : ℝ → CapFilledCarrier x d n) (T : ℝ)
      (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (K : NNReal), LipschitzWith K v →
      ContinuousOn γ (Set.Icc 0 T) → ContinuousOn η (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, γ t ∈ (chartAt (EuclideanHalfSpace 4) p).source) →
      (∀ t ∈ Set.Icc 0 T, η t ∈ (chartAt (EuclideanHalfSpace 4) p).source) →
      (∀ t ∈ Set.Ico 0 T, HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I γ (Set.Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ t)))) →
      (∀ t ∈ Set.Ico 0 T, HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I η (Set.Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (η t)))) →
      (∀ t ∈ Set.Ico 0 T, actualInwardEuclideanChartVector x d n hn p ((extChartAt I p) (γ t)) =
        v ((extChartAt I p) (γ t))) →
      (∀ t ∈ Set.Ico 0 T, actualInwardEuclideanChartVector x d n hn p ((extChartAt I p) (η t)) =
        v ((extChartAt I p) (η t))) →
      γ 0 = η 0 → Set.EqOn γ η (Set.Icc 0 T) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  dsimp only
  intro γ η T v K hv hγ hη hsγ hsη hdγ hdη heγ heη hzero
  have hcγ : ContinuousOn ((extChartAt I p) ∘ γ) (Set.Icc 0 T) := by
    intro t ht
    exact (hasMFDerivAt_extChartAt (I := I) (hsγ t ht)).continuousAt.comp_continuousWithinAt (hγ t ht)
  have hcη : ContinuousOn ((extChartAt I p) ∘ η) (Set.Icc 0 T) := by
    intro t ht
    exact (hasMFDerivAt_extChartAt (I := I) (hsη t ht)).continuousAt.comp_continuousWithinAt (hη t ht)
  have hE := ODE_solution_unique (v := fun _ => v) (fun _ => hv) hcγ (by
    intro t ht
    have h := actualNativeCurve_chart_derivative x d n hn p γ (Set.Ici t) t
      (hsγ t ⟨ht.1,ht.2.le⟩) (hdγ t ht)
    rw [heγ t ht] at h
    exact h) hcη (by
    intro t ht
    have h := actualNativeCurve_chart_derivative x d n hn p η (Set.Ici t) t
      (hsη t ⟨ht.1,ht.2.le⟩) (hdη t ht)
    rw [heη t ht] at h
    exact h) (by exact congrArg (extChartAt I p) hzero)
  intro t ht
  have h := congrArg (fun z => e.symm (I.symm z)) (hE ht)
  change e.symm (I.symm (I (e (γ t)))) = e.symm (I.symm (I (e (η t)))) at h
  rw [I.left_inv,I.left_inv,e.left_inv (hsγ t ht),e.left_inv (hsη t ht)] at h
  exact h

#print axioms actualNativeCurves_unique_in_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
