import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Sequences

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedFibers

/-- The L2 sections of any pointwise closed field form a closed set. No
measurability of the field is needed: a subsequence converges almost everywhere. -/
theorem isClosed_L2_sections_of_closed_fibers
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    (μ : Measure P) (C : P → Set F) (hC : ∀ q, IsClosed (C q)) :
    IsClosed {f : Lp F 2 μ | ∀ᵐ q ∂μ, f q ∈ C q} := by
  refine IsSeqClosed.isClosed ?_
  intro u f hu hlim
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 hu] with q hq hall
  exact (hC q).mem_of_tendsto hq (Eventually.of_forall (fun n => hall (ns n)))

/-- The same assertion for a pair of original L2 rows, without changing them
into a newly chosen field or a new physical frame. -/
theorem isClosed_L2_row_pairs_of_closed_fibers
    {P F G : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (μ : Measure P) (C : P → Set (F × G)) (hC : ∀ q, IsClosed (C q)) :
    IsClosed {f : Lp F 2 μ × Lp G 2 μ | ∀ᵐ q ∂μ, (f.1 q, f.2 q) ∈ C q} := by
  refine IsSeqClosed.isClosed ?_
  intro u f hu hlim
  have h0 := (continuous_fst.tendsto f).comp hlim
  obtain ⟨ns, hns, h0ae⟩ := (tendstoInMeasure_of_tendsto_Lp h0).exists_seq_tendsto_ae
  have h1 := ((continuous_snd.tendsto f).comp hlim).comp hns.tendsto_atTop
  obtain ⟨ks, hks, h1ae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have hkae : ∀ᵐ q ∂μ,
      Tendsto (fun n => ((u (ns (ks n))).1 q, (u (ns (ks n))).2 q))
        atTop (𝓝 (f.1 q, f.2 q)) := by
    filter_upwards [h0ae, h1ae] with q hq0 hq1
    have h0k : Tendsto (fun n => (u (ns (ks n))).1 q) atTop (𝓝 (f.1 q)) := by
      exact hq0.comp hks.tendsto_atTop
    exact h0k.prodMk_nhds hq1
  filter_upwards [hkae, ae_all_iff.2 hu] with q hq hall
  exact (hC q).mem_of_tendsto hq (Eventually.of_forall (fun n => hall (ns (ks n))))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedFibers
