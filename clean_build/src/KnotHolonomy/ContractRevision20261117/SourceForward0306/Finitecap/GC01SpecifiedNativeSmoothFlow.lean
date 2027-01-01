import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSmoothPositiveBox
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualUnitTime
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

/-- Native joint smoothness, ODE and clock for a SPECIFIED actual flow.
The original positive-box data is produced separately, never a collar input.
on one actual positive box. No smooth flow/collar is supplied as an input. -/
theorem actualSpecifiedFlow_native_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
    ∀ (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (K : NNReal) (hv : LipschitzWith K v) (δ : ℝ), 0 < δ →
      ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) × ℝ => ODE.globalSolution v hv z.1 z.2)
        ({y | y ∈ range I ∧ dist y q < δ} ×ˢ Set.Ico 0 δ) →
      (∀ y ∈ range I, dist y q < δ → ∀ t ∈ Set.Ico 0 δ,
        ODE.globalSolution v hv y t ∈ range I ∧
        I.symm (ODE.globalSolution v hv y t) ∈ actualInwardChartDomain x d n hn p ∧
        v (ODE.globalSolution v hv y t) =
          actualInwardEuclideanChartVector x d n hn p (ODE.globalSolution v hv y t) ∧
        (0 < t → 0 < (ODE.globalSolution v hv y t).ofLp 0)) →
        ContMDiffOn (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4) × ℝ)) I ∞
          (fun z => (extChartAt I p).symm (ODE.globalSolution v hv z.1 z.2))
          ({y | y ∈ range I ∧ dist y q < δ} ×ˢ Set.Ico 0 δ) ∧
        ∀ y ∈ range I, dist y q < δ → ∀ t ∈ Set.Ico 0 δ,
          HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I
            ((extChartAt I p).symm ∘ ODE.globalSolution v hv y) (Set.Ico 0 δ) t
            (ContinuousLinearMap.toSpanSingleton ℝ
              (actualNormalizedInwardVector x d n hn
                ((extChartAt I p).symm (ODE.globalSolution v hv y t)))) ∧
          actualBoundaryDefiningCandidate x d n hn
            ((extChartAt I p).symm (ODE.globalSolution v hv y t)) =
          actualBoundaryDefiningCandidate x d n hn ((extChartAt I p).symm y) + t := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro v K hv δ hδ hs hbox
  have htarget : ∀ y ∈ range I, dist y (I ((chartAt (EuclideanHalfSpace 4) p) p)) < δ →
      MapsTo (ODE.globalSolution v hv y) (Set.Ico 0 δ) (extChartAt I p).target := by
    intro y hyI hy t ht
    have hb := hbox y hyI hy t ht
    have hz0 : 0 ≤ (ODE.globalSolution v hv y t).ofLp 0 := by
      rcases hb.1 with ⟨z,hz⟩
      exact hz ▸ z.property
    exact ⟨hz0,hb.2.1.1⟩
  refine ⟨?_,?_⟩
  · exact (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp hs.contMDiffOn
      (fun z hz => htarget z.1 hz.1.1 hz.1.2 hz.2)
  · intro y hyI hy t ht
    let γ := (extChartAt I p).symm ∘ ODE.globalSolution v hv y
    have hder (s : ℝ) (hs : s ∈ Set.Ico 0 δ) :
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I γ (Set.Ico 0 δ) s
          (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ s))) := by
      have hb := hbox y hyI hy s hs
      have hd := (ODE.hasDerivAt_globalSolution v hv y s).hasDerivWithinAt (s := Set.Ico 0 δ)
      rw [hb.2.2.1] at hd
      exact actualChart_pullback_inward_derivative x d n hn p (ODE.globalSolution v hv y)
        (Set.Ico 0 δ) s hs (htarget y hyI hy) hd
    refine ⟨hder t ht,?_⟩
    have hr (s : ℝ) (hs : s ∈ Set.Ico 0 δ) :
        HasDerivWithinAt (actualBoundaryDefiningCandidate x d n hn ∘ γ) 1 (Set.Ico 0 δ) s :=
      actualDefiner_derivative_along_inward_curve x d n hn γ (Set.Ico 0 δ) s
        (hbox y hyI hy s hs).2.1.2 (hder s hs)
    have hh := unitDerivative_Ico_affine hδ hr t ht
    simpa only [γ,Function.comp_apply,ODE.globalSolution_zero] using hh

#print axioms actualSpecifiedFlow_native_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
