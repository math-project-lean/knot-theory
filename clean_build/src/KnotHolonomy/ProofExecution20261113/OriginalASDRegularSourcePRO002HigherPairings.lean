import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedFibers

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPairings

/-- For any pointwise continuous readout, the original pair of L2 rows whose
readout is AE strongly measurable forms a closed set. No measurability of the
pointwise family is assumed. This includes pairing against an arbitrary field. -/
theorem isClosed_L2_pairs_with_aestronglyMeasurable_readout
    {P F G H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
    (μ : Measure P) (T : P → F × G → H) (hT : ∀ q, Continuous (T q)) :
    IsClosed {f : Lp F 2 μ × Lp G 2 μ |
      AEStronglyMeasurable (fun q => T q (f.1 q, f.2 q)) μ} := by
  refine IsSeqClosed.isClosed ?_
  intro u f hu hlim
  have h0 := (continuous_fst.tendsto f).comp hlim
  obtain ⟨ns, hns, h0ae⟩ := (tendstoInMeasure_of_tendsto_Lp h0).exists_seq_tendsto_ae
  have h1 := ((continuous_snd.tendsto f).comp hlim).comp hns.tendsto_atTop
  obtain ⟨ks, hks, h1ae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => hu (ns (ks n)))
  filter_upwards [h0ae, h1ae] with q hq0 hq1
  have h0k : Tendsto (fun n => (u (ns (ks n))).1 q) atTop (𝓝 (f.1 q)) :=
    hq0.comp hks.tendsto_atTop
  exact ((hT q).tendsto (f.1 q, f.2 q)).comp (h0k.prodMk_nhds hq1)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPairings
