import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualLocalFlowInjection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactCollarInjection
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

/-- Actual jointly continuous and globally injective uniform-time native
flow of the entire SAME original compact boundary, with original X ODE and
r-time. This is a proved collar-map producer, not yet the double smooth atlas. -/
theorem actualBoundary_injective_native_flow (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∃ a : ℝ, 0 < a ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 a) ∧
      InjOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 a) ∧
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) ∧
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 a,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 a) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) ∧
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 a,
        actualBoundaryDefiningCandidate x d n hn (γ (b,t)) = t) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let I := modelWithCornersEuclideanHalfSpace 4
  obtain ⟨A,hA,γ,hc,hi,hd,hr⟩ := actualBoundary_global_native_flow x d n hn
  have hloc := fun p hp => actualGlobalFlow_locally_injective x d n hn p hp γ A hA hc hi hd
  obtain ⟨a,ha,haA,hinj⟩ := compact_collar_injective_of_local
    (actualBoundary x d n hn) (actualBoundary_compact x d n hn) γ A hA hc hi
    (actualBoundaryDefiningCandidate x d n hn) hr hloc
  have htime : Set.Ico 0 a ⊆ Set.Ico 0 A := fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 haA⟩
  refine ⟨a,ha,γ,hc.mono (fun z hz => ⟨hz.1,htime hz.2⟩),hinj,hi,?_,?_⟩
  · intro b hb t ht
    exact (hd b hb t (htime ht)).mono htime
  · intro b hb t ht
    exact hr b hb t (htime ht)

#print axioms actualBoundary_injective_native_flow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
