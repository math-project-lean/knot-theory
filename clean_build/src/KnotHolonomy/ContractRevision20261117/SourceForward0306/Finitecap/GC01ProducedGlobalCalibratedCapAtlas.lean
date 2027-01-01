import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualAllGeneratorOrientationFactory
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualChartAtGeneratorSelection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SameFlowBothCopiesSignedJacobian
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Topology
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- A law for chart generators of this specified double with atlas A. -/
def ProducedGeneratorOrientationLaws (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (G : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) ((Fin 3 → ℝ) × ℝ))
    (A : ChartedSpace ((Fin 3 → ℝ) × ℝ) (ActualAuxiliaryDouble x d n hn)) : Prop :=
       (∃ J : ActualAuxiliaryDouble x d n hn → ActualDoubleGenerator x d n hn, ∀ z, G (J z) = A.chartAt z) ∧
       (∀ i u, actualDoubleGeneratorCalibration x d n hn i u ^ 2 = 1) ∧
       (∀ i u, u ∈ (G i).target → ∀ᶠ v in 𝓝 u, actualDoubleGeneratorCalibration x d n hn i v =
           actualDoubleGeneratorCalibration x d n hn i u) ∧
       (∀ i j u, u ∈ (G i).target ∩ (G i).symm ⁻¹' (G j).source →
           0 < actualDoubleGeneratorCalibration x d n hn j (G j ((G i).symm u)) *
           (fderiv ℝ (fun v => G j ((G i).symm v)) u).toLinearMap.det *
           actualDoubleGeneratorCalibration x d n hn i u)

/-- The original filled cap supplies one positive-time collar and signed germs of both copies
at every boundary point. No collar, boundary flag or local-chart witness is an input.
Each copy is measured in its own inward-side neighborhood and uses the same local chart and collar. -/
theorem actualProducedCollar_signed_calibrated_compact_smooth_atlas (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let B := actualBoundary x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    ∃ H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)),
    (∀ z, (H z).val = γ z.val) ∧
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ γ (B ×ˢ Set.Ico 0 ε) ∧
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞ (collarInverseMap B ε γ H)
      (range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) ∧
    ∃ hU : IsOpen (range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)),
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let e := collarProductHomeomorph B ε γ H
    ∃ he : ∀ a, e a ∈ subsetBoundary B U ↔ a ∈ boundedHalfBoundary B ε,
    let c := fun p : B => collarDoubleEuclideanSeam B U ε hU e he p (actualBoundaryPartialChart x d n hn p)
    ∃ A : ChartedSpace ((Fin 3 → ℝ) × ℝ) (ActualAuxiliaryDouble x d n hn),
      (letI := A; IsManifold (modelWithCornersSelf ℝ ((Fin 3 → ℝ) × ℝ)) ∞ (ActualAuxiliaryDouble x d n hn)) ∧
      A.atlas = doubleAtlasFromSeam x d n hn c ∧
      CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) ∧
      ProducedGeneratorOrientationLaws x d n hn (actualDoubleGeneratorChart x d n hn U ε hU e he) A ∧
      (∀ p : B, c p ∈ A.atlas ∧ ∀ side : Bool, inclusion B side p.val ∈ (c p).source) ∧
      ∀ p : B, ∃ C : CalibratedLocalBoundaryFlowChart B γ p.val
                      (actualFilledPointCalibration x d n hn p.val),
      let bc := actualBoundaryPartialChart x d n hn p
      let E := extChartAt I p.val
      ∀ side : Bool, ∀ z : EuclideanSpace ℝ (Fin 4), tangentialProjectCLM4 z ∈ bc.target →
        (bc.symm (tangentialProjectCLM4 z)).val ∈ C.domain →
        z.ofLp 0 ∈ Set.Ico 0 (min C.time ε) →
        let transition := (fun w => tangentNormalSplit4.symm (c p (inclusion B side (E.symm w))))
        (transition =ᶠ[𝓝[positiveHalf4] (C.chart z)]
          (fun w => tangentNormalSplit4.symm (actualSeamSideLinear side (tangentNormalSplit4 (C.chart.symm w))))) ∧
        0 < (if side then (1 : ℝ) else -1) * (fderivWithin ℝ transition (C.chart.target ∩ positiveHalf4) (C.chart z)).toLinearMap.det := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  have hall := actualBoundary_allGenerator_orientation_collar x d n hn
  dsimp only at hall
  refine hall.elim (fun ε hεrest => ?_)
  have hε := hεrest.1
  refine hεrest.2.elim (fun γ hγ => ?_)
  refine hγ.elim (fun H hHrest => ?_)
  have hH := hHrest.1
  refine hHrest.2.elim (fun hU hs => ?_)
  have hf := hs.1
  have hi := hs.2.1
  have h0 := hs.2.2.1
  have hclock := hs.2.2.2.1
  have hODE := hs.2.2.2.2.1
  refine hs.2.2.2.2.2.elim (fun he hgs => ?_)
  refine ⟨ε,hε,γ,H,hH,hf,hi,hU,?_⟩
  refine ⟨he,?_⟩
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  let c := fun p : B => collarDoubleEuclideanSeam B U ε hU e he p (actualBoundaryPartialChart x d n hn p)
  have hc : ∀ (p : B) (side : Bool), inclusion B side p.val ∈ (c p).source := by
    intro p side
    let z : BoundedHalfProduct B ε := (p,⟨0,le_rfl,hε⟩)
    have hh := (collarDoubleEuclideanSeam_source_copy B U ε hU e he p
      (actualBoundaryPartialChart x d n hn p) side z).2 (actualBoundaryPartialChart_center x d n hn p)
    have hw : (collarDoubleHomeomorph B U ε hU e he (inclusion (boundedHalfBoundary B ε) side z)).val =
        inclusion B side p.val := by
      rw [collarDoubleHomeomorph_copy]
      exact congrArg (inclusion B side) ((collarProductHomeomorph_readback B ε γ H hH z).trans (h0 p.val p.property))
    rw [hw] at hh
    exact hh
  let A := actualDoubleChartedSpaceOfCollar x d n hn ε hε γ H hH hU h0 hclock
  refine ⟨A, actualDoubleChartedSpaceOfCollar_isManifold x d n hn ε hε γ H hH hU h0 hclock hf hi, rfl,
    actualAuxiliaryDouble_compact x d n hn, actualAuxiliaryDouble_hausdorff x d n hn,
    ⟨actualDoubleChartAt_generatorSelection x d n hn ε hε γ H hH hU h0 hclock he, hgs⟩, ?_, ?_⟩
  · intro p
    exact ⟨Or.inl ⟨p,rfl⟩,hc p⟩
  intro p
  obtain ⟨C⟩ := actualGlobalFlow_local_calibrated_chart x d n hn p.val p.property γ ε hε
    hf.continuousOn h0 hODE
  refine ⟨C,?_⟩
  dsimp only
  intro side z hu hb ht
  exact ⟨actualCopySeam_sameFlow_signed_inverse_germ x d n hn p ε γ H hH hU he
    C.toOrientedLocalBoundaryFlowChart.toLocalBoundaryFlowChart side z hu hb ht,
    actualCopySeam_sameFlow_signed_det x d n hn p ε γ H hH hU he
      C.toOrientedLocalBoundaryFlowChart side z hu hb ht⟩
#print axioms actualProducedCollar_signed_calibrated_compact_smooth_atlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
