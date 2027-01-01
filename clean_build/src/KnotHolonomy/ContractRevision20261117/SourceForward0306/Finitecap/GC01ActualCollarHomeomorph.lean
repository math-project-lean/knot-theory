import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOpenSmoothCollar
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

/-- An actual collar homeomorphism of the SAME original compact 4D F:
the map is exactly its constructed native flow, the range is OPEN, and
normal time is exactly the original r. No arbitrary space isomorphism is used. -/
theorem actualBoundary_collar_homeomorph (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      ∃ H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
        ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)),
      (∀ z, (H z).val = γ z.val) ∧
      IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) ∧
      ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ γ
        (actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ∧
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) ∧
      (∀ z, actualBoundaryDefiningCandidate x d n hn (H z).val = z.val.2) ∧
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 ε,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 ε) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  obtain ⟨a,ha,ε,hε,hεa,γ,hclosed,hsmooth,hopen,hi,hr,hd⟩ :=
    actualBoundary_open_smooth_collar x d n hn
  let D := actualBoundary x d n hn ×ˢ Set.Ico 0 ε
  let K := actualBoundary x d n hn ×ˢ Set.Icc 0 a
  have hDK : D ⊆ K := fun z hz => ⟨hz.1,hz.2.1,(lt_of_lt_of_le hz.2.2 hεa).le⟩
  have hE : Topology.IsEmbedding (fun z : D => γ z.val) :=
    hclosed.isEmbedding.comp (Topology.IsEmbedding.inclusion hDK)
  let H := hE.toHomeomorph
  have hH : ∀ z : D, (H z).val = γ z.val := fun _ => rfl
  have hrange : range (fun z : D => γ z.val) = γ '' D := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  refine ⟨ε,hε,γ,H,hH,?_,hsmooth,hi,?_,hd⟩
  · rw [hrange]
    exact hopen
  · intro z
    rw [hH]
    exact hr z.val.1 z.property.1 z.val.2 ⟨z.property.2.1,(lt_of_lt_of_le z.property.2.2 hεa).le⟩

#print axioms actualBoundary_collar_homeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
