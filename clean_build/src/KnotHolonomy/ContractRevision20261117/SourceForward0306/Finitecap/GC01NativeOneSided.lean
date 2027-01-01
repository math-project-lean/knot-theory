import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativeSmoothFlow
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

/-- Convert the actual positive-box native derivative to the right-sided
derivative used by ODE uniqueness, including t=0. -/
theorem actualNative_derivative_right (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (γ : ℝ → CapFilledCarrier x d n) (a t : ℝ), t ∈ Set.Ico 0 a →
      HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I γ (Set.Ico 0 a) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ t))) →
      HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I γ (Set.Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ t))) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  dsimp only
  intro γ a t ht hd
  apply hd.mono_of_mem_nhdsWithin
  apply Filter.mem_of_superset (Ico_mem_nhdsGE ht.2)
  intro s hs
  exact ⟨le_trans ht.1 hs.1,hs.2⟩

#print axioms actualNative_derivative_right
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
