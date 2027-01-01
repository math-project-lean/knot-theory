import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleGeneratorOrientationRecovery
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleGeneratorLocalOrientationRecovery
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Actual original 4D F collar, with BOTH directions natively C-infinity,
OPEN image, exact same global native flow, original boundary and original
r-time. The inverse is the actual homeomorphism inverse, proved equal to
constructed local inverse charts. No collar/ODE/smooth-inverse premise occurs. -/
theorem actualBoundary_allGenerator_orientation_collar (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      ∃ H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
        ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)),
      (∀ z, (H z).val = γ z.val) ∧
      ∃ hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)),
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
      ∃ he : ∀ z, collarProductHomeomorph (actualBoundary x d n hn) ε γ H z ∈
        subsetBoundary (actualBoundary x d n hn)
          (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) ↔
        z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε,
      let B := actualBoundary x d n hn
      let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
      let G := actualDoubleGeneratorChart x d n hn U ε hU (collarProductHomeomorph B ε γ H) he
      (∀ i u, actualDoubleGeneratorCalibration x d n hn i u ^ 2 = 1) ∧
      (∀ i u, u ∈ (G i).target → ∀ᶠ v in 𝓝 u, actualDoubleGeneratorCalibration x d n hn i v =
        actualDoubleGeneratorCalibration x d n hn i u) ∧
      ∀ i j u, u ∈ (G i).target ∩ (G i).symm ⁻¹' (G j).source →
        0 < actualDoubleGeneratorCalibration x d n hn j (G j ((G i).symm u)) *
          (fderiv ℝ (fun v => G j ((G i).symm v)) u).toLinearMap.det *
          actualDoubleGeneratorCalibration x d n hn i u := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  obtain ⟨ε,hε,γ,H,hH,hU,hforward,hinverse,hi,hr,hd,K,s,hcover,htime⟩ :=
    actualBoundary_calibrated_bismooth_collar x d n hn
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  have he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε :=
    collarProductHomeomorph_boundary B ε γ H hH hi (actualBoundaryDefiningCandidate x d n hn)
      (actualBoundaryDefiningCandidate_zero x d n hn) hr
  refine ⟨ε,hε,γ,H,hH,hU,hforward,hinverse,hi,hr,hd,he,?_⟩
  exact ⟨actualDoubleGeneratorCalibration_sq x d n hn,
    actualDoubleGeneratorCalibration_locallyConstant x d n hn U ε hU e he,
    actualDoubleGenerator_calibrated_positive x d n hn ε γ H hH hU he hi hforward hinverse K s hcover htime⟩

#print axioms actualBoundary_allGenerator_orientation_collar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
