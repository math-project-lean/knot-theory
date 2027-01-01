import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SpecifiedNativeSmoothFlow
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

/-- Local flows are parameterized by the SAME original boundary points,
not a replacement Euclidean boundary. The open base neighborhood, positive
time, identity, original native ODE and exact clock are constructed. -/
theorem actualSpecifiedFlow_boundary_family (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
    ∀ (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (K : NNReal) (hv : LipschitzWith K v) (a : ℝ), 0 < a →
      ContMDiffOn (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4) × ℝ)) I ∞
        (fun z => (extChartAt I p).symm (ODE.globalSolution v hv z.1 z.2))
        ({y | y ∈ range I ∧ dist y q < a} ×ˢ Set.Ico 0 a) →
      (∀ y ∈ range I, dist y q < a → ∀ t ∈ Set.Ico 0 a,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I
          ((extChartAt I p).symm ∘ ODE.globalSolution v hv y) (Set.Ico 0 a) t
          (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn
            ((extChartAt I p).symm (ODE.globalSolution v hv y t)))) ∧
        actualBoundaryDefiningCandidate x d n hn ((extChartAt I p).symm (ODE.globalSolution v hv y t)) =
          actualBoundaryDefiningCandidate x d n hn ((extChartAt I p).symm y) + t) →
    ∃ U : Set (CapFilledCarrier x d n), IsOpen U ∧ p ∈ U ∧
      ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      γ = (fun z => (extChartAt I p).symm (ODE.globalSolution v hv (extChartAt I p z.1) z.2)) ∧
      ContinuousOn γ ((U ∩ actualBoundary x d n hn) ×ˢ Set.Ico 0 a) ∧
      (∀ b ∈ U ∩ actualBoundary x d n hn, γ (b,0) = b) ∧
      (∀ b ∈ U ∩ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 a,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 a) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) ∧
      (∀ b ∈ U ∩ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 a,
        actualBoundaryDefiningCandidate x d n hn (γ (b,t)) = t) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  let q := I (e p)
  dsimp only
  intro v K hv a ha hs hflow
  have hps : p ∈ e.source := mem_chart_source (EuclideanHalfSpace 4) p
  have hc := (hasMFDerivAt_extChartAt (I := I) hps).continuousAt
  have hsrc : ∀ᶠ b in nhds p, b ∈ e.source := e.open_source.mem_nhds hps
  have hnear : ∀ᶠ b in nhds p, dist (extChartAt I p b) q < a :=
    hc.eventually (Metric.ball_mem_nhds q ha)
  obtain ⟨U,hUsub,hU,hpU⟩ := mem_nhds_iff.mp (hsrc.and hnear)
  let γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n :=
    fun z => (extChartAt I p).symm (ODE.globalSolution v hv (extChartAt I p z.1) z.2)
  have hI (b : CapFilledCarrier x d n) : extChartAt I p b ∈ range I := ⟨e b,rfl⟩
  have hchart : ContinuousOn (extChartAt I p) U := by
    exact ((contMDiffOn_extChartAt (n := ∞) (I := I) (x := p)).continuousOn).mono
      (fun b hb => (hUsub hb).1)
  have hsource (b : CapFilledCarrier x d n) (hb : b ∈ U) : b ∈ (extChartAt I p).source := by
    simpa only [extChartAt, OpenPartialHomeomorph.extend_source] using (hUsub hb).1
  refine ⟨U,hU,hpU,γ,rfl,?_,?_,?_,?_⟩
  · have hm : ContinuousOn (fun z : CapFilledCarrier x d n × ℝ =>
        (extChartAt I p z.1,z.2)) ((U ∩ actualBoundary x d n hn) ×ˢ Set.Ico 0 a) :=
      (hchart.comp continuousOn_fst (fun z hz => hz.1.1)).prodMk continuousOn_snd
    have hsC : ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin 4) × ℝ =>
          (extChartAt I p).symm (ODE.globalSolution v hv z.1 z.2))
        ({y | y ∈ range I ∧ dist y q < a} ×ˢ Set.Ico 0 a) := hs.continuousOn
    have hmap : MapsTo (fun z : CapFilledCarrier x d n × ℝ =>
        (extChartAt I p z.1,z.2))
        ((U ∩ actualBoundary x d n hn) ×ˢ Set.Ico 0 a)
        ({y | y ∈ range I ∧ dist y q < a} ×ˢ Set.Ico 0 a) :=
      fun z hz => ⟨⟨hI z.1,(hUsub hz.1.1).2⟩,hz.2⟩
    have hout := hsC.comp hm hmap
    exact hout
  · intro b hb
    change (extChartAt I p).symm (ODE.globalSolution v hv (extChartAt I p b) 0) = b
    rw [ODE.globalSolution_zero]
    exact (extChartAt I p).left_inv (hsource b hb.1)
  · intro b hb t ht
    exact (hflow (extChartAt I p b) (hI b) (hUsub hb.1).2 t ht).1
  · intro b hb t ht
    have h := (hflow (extChartAt I p b) (hI b) (hUsub hb.1).2 t ht).2
    rw [(extChartAt I p).left_inv (hsource b hb.1),
      actualBoundaryDefiningCandidate_zero x d n hn b hb.2,zero_add] at h
    exact h

#print axioms actualSpecifiedFlow_boundary_family
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
