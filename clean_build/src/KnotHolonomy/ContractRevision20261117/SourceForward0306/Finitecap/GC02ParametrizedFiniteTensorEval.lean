import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualBoundaryFiniteTensor
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
variable {E H M F K N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [CompactSpace N] [T2Space N]

private theorem parametrizedChartCoordinates_smoothAt
    (f : M → N) (a : N) (p : M) (hp : f p ∈ (chartAt K a).source)
    (X : (q : M) → TangentSpace J (f q))
    (hX : ContMDiffAt I J.tangent ∞ (fun q => (TotalSpace.mk' F (f q) (X q) : TangentBundle J N)) p) :
    ContMDiffAt I 𝓘(ℝ,F) ∞ (fun q => (trivializationAt F (TangentSpace J) a).continuousLinearMapAt ℝ (f q) (X q)) p := by
  let e := trivializationAt F (TangentSpace J) a
  have hbase : f p ∈ e.baseSet := by simpa only [e,TangentBundle.trivializationAt_baseSet] using hp
  have h := ((e.contMDiffAt_iff (IM := I) (IB := J) (n := ∞)
    (f := fun q => (TotalSpace.mk' F (f q) (X q) : TangentBundle J N)) (x₀ := p)
    (e.mem_source.mpr hbase)).mp hX)
  apply h.2.congr_of_eventuallyEq
  filter_upwards [h.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)] with q hq
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq _

/-- Evaluation of the specified finite tensor on sections along a smooth map.
This is used for the actual collar base projection, not arbitrary changed data. -/
theorem finiteSeedTensor_smoothAt_along
    (seed : F →L[ℝ] F →L[ℝ] ℝ) {t : Finset N} (w : SmoothPartitionOfUnity t J N univ)
    (hw : w.IsSubordinate (fun i : t => (chartAt K i.val).source))
    (f : M → N) (p : M) (hf : ContMDiffAt I J ∞ f p)
    (X Y : (q : M) → TangentSpace J (f q))
    (hX : ContMDiffAt I J.tangent ∞ (fun q => (TotalSpace.mk' F (f q) (X q) : TangentBundle J N)) p)
    (hY : ContMDiffAt I J.tangent ∞ (fun q => (TotalSpace.mk' F (f q) (Y q) : TangentBundle J N)) p) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun q => finiteSeedTensor J seed w (f q) (X q) (Y q)) p := by
  classical
  have H : (fun q => finiteSeedTensor J seed w (f q) (X q) (Y q)) =
      (fun q => ∑ i : t, w i (f q) * seed
        ((trivializationAt F (TangentSpace J) (i : N)).continuousLinearMapAt ℝ (f q) (X q))
        ((trivializationAt F (TangentSpace J) (i : N)).continuousLinearMapAt ℝ (f q) (Y q))) :=
    funext (fun q => finiteSeedTensor_apply J seed w (f q) (X q) (Y q))
  rw [H]
  apply ContMDiffAt.sum
  intro i _
  by_cases hp : f p ∈ (chartAt K i.val).source
  · apply (((w i).contMDiff.contMDiffAt).comp p hf).mul
    exact ((seed.contDiff.contMDiff.contMDiffAt.comp p
      (parametrizedChartCoordinates_smoothAt I J f i.val p hp X hX)).clm_apply
        (parametrizedChartCoordinates_smoothAt I J f i.val p hp Y hY))
  · have hn : f p ∉ tsupport (w i) := fun h => hp (hw i h)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.preimage_mem_nhds ((isClosed_tsupport (w i)).isOpen_compl.mem_nhds hn)] with q hq
    have hz : w i (f q) = 0 := by
      by_contra hh
      exact hq (subset_closure hh)
    simp [hz]

#print axioms finiteSeedTensor_smoothAt_along
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
