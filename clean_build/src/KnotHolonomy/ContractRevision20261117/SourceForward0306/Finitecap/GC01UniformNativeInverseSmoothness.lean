import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeInverseSmoothness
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

/-- The inverse of the actual global collar homeomorphism is natively
C-infinity on a uniform smaller collar. The finite actual local chart cover
and its produced common time are consumed, not assumed. -/
theorem actualCollarInverse_uniformly_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (ε : ℝ), 0 < ε → ∀ (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
      (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
        ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val))),
      (∀ z, (H z).val = γ z.val) →
      ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 ε) →
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) →
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 ε,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 ε) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
        (collarInverseMap (actualBoundary x d n hn) ε γ H)
        (γ '' (actualBoundary x d n hn ×ˢ Set.Ico 0 δ)) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro ε hε γ H hH hc hi hd
  obtain ⟨C,s,hcover,δ,hδ,hδε,hδC⟩ := actualGlobalFlow_finite_collar_charts
    x d n hn γ ε hε hc hi hd
  let β := collarInverseMap (actualBoundary x d n hn) ε γ H
  let R := range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)
  have htime : Set.Ico 0 δ ⊆ Set.Ico 0 ε := fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 hδε⟩
  have hsubset : γ '' (actualBoundary x d n hn ×ˢ Set.Ico 0 δ) ⊆ R := by
    rintro y ⟨z,hz,rfl⟩
    exact ⟨⟨z,⟨hz.1,htime hz.2⟩⟩,rfl⟩
  refine ⟨δ,hδ,hδε,?_⟩
  intro y hy
  obtain ⟨z,hz,hzy⟩ := hy
  have hβy : β y = z := collarInverseMap_eq_of_image
    (actualBoundary x d n hn) ε γ H hH z ⟨hz.1,htime hz.2⟩ y hzy
  rcases mem_iUnion.mp (hcover hz.1) with ⟨p,hp⟩
  rcases mem_iUnion.mp hp with ⟨hps,hzp⟩
  have hyR : y ∈ R := hsubset ⟨z,hz,hzy⟩
  have hb : (β y).1 ∈ (C p).domain := by rw [hβy]; exact hzp
  have ht : (β y).2 < (C p).time := by
    rw [hβy]
    exact lt_of_lt_of_le hz.2.2 (hδC p hps)
  exact (actualCollarInverse_smoothWithinAt x d n hn p.val ε γ H hH (C p) y hyR hb ht).mono hsubset

#print axioms actualCollarInverse_uniformly_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
