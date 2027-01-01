import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeInverseChartFormula
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarInverseContinuity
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

/-- Native C-infinity regularity of the actual collar inverse at every point
controlled by one actually produced local chart. Continuity only localizes
the inverse; its smoothness follows from the proved exact chart formula. -/
theorem actualCollarInverse_smoothWithinAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (ε : ℝ) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
      (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
        ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val))),
      (∀ z, (H z).val = γ z.val) →
      let β := collarInverseMap (actualBoundary x d n hn) ε γ H
      let R := range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)
      ∀ (C : LocalBoundaryFlowChart (actualBoundary x d n hn) γ p) (y : CapFilledCarrier x d n),
      y ∈ R → (β y).1 ∈ C.domain → (β y).2 < C.time →
      ContMDiffWithinAt I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞ β R y := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro ε γ H hH C y hy hb ht
  let β := collarInverseMap (actualBoundary x d n hn) ε γ H
  let R := range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)
  let D := R ∩ β ⁻¹' (C.domain ×ˢ Set.Iio C.time)
  have hyD : y ∈ D := ⟨hy,hb,ht⟩
  have hβc : ContinuousWithinAt β R y :=
    collarInverseMap_continuousOn (actualBoundary x d n hn) ε γ H y hy
  have hDn : D ∈ nhdsWithin y R :=
    Filter.inter_mem self_mem_nhdsWithin
      (hβc.eventually ((C.domain_open.prod isOpen_Iio).mem_nhds ⟨hb,ht⟩))
  have hformula (z : CapFilledCarrier x d n) (hz : z ∈ D) :=
    actualCollarInverse_chart_formula x d n hn p ε γ H hH C z hz.1 hz.2.1 hz.2.2
  let α := fun z : CapFilledCarrier x d n => C.chart.symm (extChartAt I p z)
  have hchart : ContMDiffOn I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ∞
      (extChartAt I p) D :=
    (contMDiffOn_extChartAt (n := ∞) (I := I) (x := p)).mono (fun z hz => (hformula z hz).1)
  have hα : ContMDiffOn I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ∞ α D :=
    C.inverse_smooth.contMDiffOn.comp hchart (fun z hz => (hformula z hz).2.1)
  have hstart : ContMDiffOn I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ∞
      (fun z => α z - normalProjection4 (α z)) D :=
    hα.sub (normalProjection4.contMDiff.comp_contMDiffOn hα)
  have hbase : ContMDiffOn I I ∞
      (fun z => (extChartAt I p).symm (α z - normalProjection4 (α z))) D :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp hstart
      (fun z hz => (hformula z hz).2.2.1)
  have htime : ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ (fun z => (α z).ofLp 0) D :=
    (EuclideanSpace.proj (0 : Fin 4)).contMDiff.comp_contMDiffOn hα
  have hpair := hbase.prodMk htime
  have hβD : ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞ β D :=
    hpair.congr (fun z hz => (hformula z hz).2.2.2)
  exact (hβD y hyD).mono_of_mem_nhdsWithin hDn

#print axioms actualCollarInverse_smoothWithinAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
