import KnotHolonomy.ContractRevision20261020.NativeSchwartzLocalSobolev

set_option maxHeartbeats 8000000

/-! The retained dense actual Schwartz graph passes the compact Sobolev
bound to the SAME weak-H1 value class. Both the varying bound and the
function limit are passed quantitatively in the original measure. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators SchwartzMap LineDeriv
namespace KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open NativeCovariantCalculus NativeLpVaryingBoundLimit

theorem nativeWeakGraph_real_compact_L4_bound (C : Set (Model 4)) (hC : IsCompact C) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ u : EuclideanWeakGraph.AmbientWeakH1,
      eLpNorm (fun x => (EuclideanWeakGraph.value EuclideanWeakGraph.ambientDirections u x).re)
        4 (volume.restrict C) ≤ L * ‖u‖ₑ := by
  obtain ⟨L,hL,hbound⟩ := nativeSchwartz_real_compact_L4_bound C hC
  refine ⟨L,hL,?_⟩
  intro u
  obtain ⟨s,hs,hconv⟩ := mem_closure_iff_seq_limit.mp
    (EuclideanSchwartzCore.ambientSchwartz_graph_denseRange u)
  choose f hf using hs
  have hseq : Tendsto (fun n => EuclideanWeakGraph.fromSchwartz
      EuclideanWeakGraph.ambientDirections (f n)) atTop (𝓝 u) := by
    have heq : (fun n => EuclideanWeakGraph.fromSchwartz
        EuclideanWeakGraph.ambientDirections (f n)) = s := funext hf
    rw [heq]
    exact hconv
  have hv : Tendsto (fun n => (f n).toLp 2 volume) atTop
      (𝓝 (EuclideanWeakGraph.value EuclideanWeakGraph.ambientDirections u)) := by
    simpa only [Function.comp_def,EuclideanWeakGraph.value_fromSchwartz] using
      ((EuclideanWeakGraph.value EuclideanWeakGraph.ambientDirections).continuous.tendsto u).comp hseq
  let v := EuclideanWeakGraph.value EuclideanWeakGraph.ambientDirections u
  have h0 : Tendsto (fun n => eLpNorm ((fun x => f n x) - (v : Model 4 → ℂ)) 2 volume)
      atTop (𝓝 0) := by
    have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (f n).toLp 2 volume) v).mp hv
    have heq (n : ℕ) : eLpNorm ((⇑((f n).toLp 2 volume)) - (v : Model 4 → ℂ)) 2 volume =
        eLpNorm ((fun x => f n x) - (v : Model 4 → ℂ)) 2 volume :=
      eLpNorm_congr_ae (((f n).coeFn_toLp 2 volume).sub EventuallyEq.rfl)
    simpa only [heq] using hh
  have hreal := nativeRealPart_restrict_L2_tendsto_zero volume C
    (fun n x => f n x) (v : Model 4 → ℂ)
    (fun n => (f n).continuous.aestronglyMeasurable)
    (Lp.aestronglyMeasurable v) h0
  have hmeasure : TendstoInMeasure (volume.restrict C) (fun n x => (f n x).re)
      atTop (fun x => (v x).re) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hreal
  have hnorm : Tendsto (fun n => ‖EuclideanWeakGraph.fromSchwartz
      EuclideanWeakGraph.ambientDirections (f n)‖ₑ) atTop (𝓝 ‖u‖ₑ) := by
    simpa only [Function.comp_def,ofReal_norm] using
      (ENNReal.continuous_ofReal.tendsto ‖u‖).comp hseq.norm
  exact nativeLp_bound_of_tendstoInMeasure (volume.restrict C) 4
    (fun n x => (f n x).re) (fun x => (v x).re)
    (fun n => (Complex.reCLM.continuous.comp (f n).continuous).aestronglyMeasurable.restrict)
    hmeasure (fun n => L * ‖EuclideanWeakGraph.fromSchwartz
      EuclideanWeakGraph.ambientDirections (f n)‖ₑ) (L * ‖u‖ₑ)
    (ENNReal.Tendsto.const_mul hnorm (Or.inr hL)) (fun n => hbound (f n))

end KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
