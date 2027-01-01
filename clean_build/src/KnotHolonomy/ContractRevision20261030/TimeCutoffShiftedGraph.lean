import KnotHolonomy.ContractRevision20261030.ClosedGraphSmallShift
import KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime

/-! Only the algebra and original time-measure transport needed for the
actual shifted graph cutoff. The graph is an arbitrary fixed submodule
argument here; no definition of the physical closed Hessian is unfolded
while checking this elementary proof. The actual caller supplies its
already verified original minimal-graph pair.
SOURCE_ONLY pending a matching kernel-on receipt. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261030.TimeCutoffShiftedGraph
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261030.ClosedGraphSmallShift
open KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime

private theorem positiveTimeTail_ae
    (P : ℝ → Prop) (hp : ∀ᵐ t ∂nativeEndTailTimeMeasure, P t.val)
    (hout : ∀ t, t ∉ Ioi (1 : ℝ) → P t) : ∀ᵐ t ∂(volume : Measure ℝ), P t := by
  have hr : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 1), P t := by
    rw [← nativeEndTailTimeMeasure_map]
    change (Measure.map (Subtype.val : Completion.PositiveTime → ℝ) nativeEndTailTimeMeasure)
      {t | ¬ P t} = 0
    have hE : MeasurableEmbedding (Subtype.val : Completion.PositiveTime → ℝ) :=
      Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
    rw [hE.map_apply]
    exact hp
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hr] with t ht
  by_cases hh : t ∈ Ioi (1 : ℝ)
  · exact ht hh
  · exact hout t hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem originalTimeCutoff_shifted_graph_ae
    (G : Submodule ℝ (E × E)) (s : ℝ)
    (U V : Completion.PositiveTime → E)
    (hgraph : ∀ᵐ t ∂nativeEndTailTimeMeasure, (U t,V t) ∈ G)
    (chi : ℝ → ℝ) (htail : tsupport chi ⊆ Ioi (1 : ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (originalTimeCutoff chi U t,originalTimeCutoff chi (V-s • U) t) ∈ shiftedGraph G s := by
  let Z := V-s • U
  let GS := shiftedGraph G s
  apply positiveTimeTail_ae
  · filter_upwards [hgraph] with t ht
    change (originalTimeCutoff chi U t.val,originalTimeCutoff chi Z t.val) ∈ GS
    rw [originalTimeCutoff_atPositive,originalTimeCutoff_atPositive]
    have hp : (U t,Z t) ∈ GS := by
      change (U t,(V t-s • U t)+s • U t) ∈ G
      simpa only [sub_add_cancel] using ht
    exact GS.smul_mem (chi t.val) hp
  · intro t ht
    rw [originalTimeCutoff_zero chi U htail t ht,
      originalTimeCutoff_zero chi (V-s • U) htail t ht]
    exact GS.zero_mem

#print axioms originalTimeCutoff_shifted_graph_ae
end KnotHolonomy.ContractRevision20261030.TimeCutoffShiftedGraph
end
