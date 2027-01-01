import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBiSmoothCollar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFiniteCalibratedCollarCharts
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

/-- Actual original 4D F collar, with BOTH directions natively C-infinity,
OPEN image, exact same global native flow, original boundary and original
r-time. The inverse is the actual homeomorphism inverse, proved equal to
constructed local inverse charts. No collar/ODE/smooth-inverse premise occurs. -/
theorem actualBoundary_calibrated_bismooth_collar (x : TargetSpectralPoint)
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
      ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
        (collarInverseMap (actualBoundary x d n hn) ε γ H)
        (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) ∧
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) ∧
      (∀ z, actualBoundaryDefiningCandidate x d n hn (H z).val = z.val.2) ∧
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 ε,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 ε) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) ∧
      ∃ C : (p : actualBoundary x d n hn) → CalibratedLocalBoundaryFlowChart
        (actualBoundary x d n hn) γ p.val (actualFilledPointCalibration x d n hn p.val),
      ∃ s : Finset (actualBoundary x d n hn),
        actualBoundary x d n hn ⊆ ⋃ p ∈ s, (C p).domain ∧ ∀ p ∈ s, ε ≤ (C p).time := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  obtain ⟨ε,hε,γ,H,hH,hopen,hforward,hinverse,hi,hrH,hd⟩ := actualBoundary_bismooth_collar x d n hn
  obtain ⟨C,s,hcover,δ,hδ,hδε,hδC⟩ := actualGlobalFlow_finite_calibrated_collar_charts
    x d n hn γ ε hε hforward.continuousOn hi hd
  obtain ⟨J,hJ,hmatch⟩ := restrict_collar_homeomorph (actualBoundary x d n hn) ε δ hδε γ H hH
  have hsub : actualBoundary x d n hn ×ˢ Set.Ico 0 δ ⊆
      actualBoundary x d n hn ×ˢ Set.Ico 0 ε :=
    fun z hz => ⟨hz.1,hz.2.1,lt_of_lt_of_le hz.2.2 hδε⟩
  have hr : ∀ z ∈ actualBoundary x d n hn ×ˢ Set.Ico 0 ε,
      actualBoundaryDefiningCandidate x d n hn (γ z) = z.2 := by
    intro z hz
    have h := hrH ⟨z,hz⟩
    rw [hH] at h
    exact h
  have hsmallOpen := collar_smaller_range_open (actualBoundary x d n hn) ε δ hδε γ
    (actualBoundaryDefiningCandidate x d n hn)
    (actualBoundaryDefiningCandidate_smooth x d n hn).continuous hr hopen
  have hinv : ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
      (collarInverseMap (actualBoundary x d n hn) δ γ J)
      (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 δ) => γ z.val)) := by
    have hmono := hinverse.mono (show γ '' (actualBoundary x d n hn ×ˢ Set.Ico 0 δ) ⊆
        range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val) from by
      rintro y ⟨z,hz,rfl⟩
      exact ⟨⟨z,hsub hz⟩,rfl⟩)
    apply (hmono.congr hmatch).mono
    rintro y ⟨z,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  refine ⟨δ,hδ,γ,J,hJ,hsmallOpen,hforward.mono hsub,hinv,hi,?_,?_,C,s,hcover,hδC⟩
  · intro z
    rw [hJ]
    exact hr z.val (hsub z.property)
  · intro b hb t ht
    have htime : Set.Ico 0 δ ⊆ Set.Ico 0 ε := fun s hs => ⟨hs.1,lt_of_lt_of_le hs.2 hδε⟩
    exact (hd b hb t (htime ht)).mono htime

#print axioms actualBoundary_calibrated_bismooth_collar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
