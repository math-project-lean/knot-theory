import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Top" => actualCompactNativeTopForms x d n hn

/-- Single actual native chart, with the cutoff constructed from the support
of the genuine compact complex form, not supplied as a new SOURCE hypothesis. -/
theorem nativeTrace_single_actual_chart (F : SC02Data x d n hn) (a : Top) (p : M)
    (hs : actualTopFormSupport x d n hn a.val ⊆ (sc02Chart x d n hn p).source) :
    F.Tplus a = ∫ z in (sc02Chart x d n hn p).target,
      signedTopCoefficient x d n hn a.val p z ∂volume := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  letI := capInterior_t2Space x d n hn
  letI := capInterior_secondCountable x d n hn
  letI := ChartedSpace.locallyCompactSpace E4 M
  let C := sc02Chart x d n hn p
  let K := actualTopFormSupport x d n hn a.val
  have hK : IsClosed K := isClosed_closure
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I4 hK
    (fun _ : Fin 1 => C.source) (fun _ => C.open_source)
    (fun q hq => mem_iUnion.mpr ⟨0,hs hq⟩)
  let P : NativeTracePartition x d n hn K (Fin 1) :=
    ⟨fun _ => p,fun i => w i,fun i => (w i).contMDiff.continuous,fun _ hu => w.sum_eq_one hu,hw⟩
  rw [F.trace_readback (Fin 1) K P a Subset.rfl]
  change (∑ _i : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  change chartTrace C (w 0) (signedTopCoefficient x d n hn a.val p) = _
  unfold chartTrace
  rw [←integral_indicator C.open_target.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ C.target
  · simp only [chartSupportedCoefficient,indicator_of_mem hz]
    by_cases ha : C.symm z ∈ K
    · have he : w 0 (C.symm z) = 1 := by
        simpa only [finsum_eq_sum_of_fintype,Fin.sum_univ_one] using w.sum_eq_one ha
      rw [he,one_smul]
    · rw [signedTopCoefficient_zero x d n hn a.val p z ha,smul_zero]
  · simp [chartSupportedCoefficient,indicator_of_notMem hz]

/-- An actual SC03 client applies the canonical SC02 integral to the
retained 030 exact differential, on any of the literal native chart supports.
Global Stokes and deck matching remain separate SC03 obligations. -/
theorem SC03_local_actual_D_uses_SC02 (a : capComplexSmoothSubmodule x d n hn 3)
    (h : IsCompact (actualTopFormSupport x d n hn (capComplexDLinear x d n hn 3 a)))
    (p : M) (hs : actualTopFormSupport x d n hn (capComplexDLinear x d n hn 3 a) ⊆
      (sc02Chart x d n hn p).source) :
    (actualSC02 x d n hn).Tplus ⟨capComplexDLinear x d n hn 3 a,h⟩ =
      ∫ z in (sc02Chart x d n hn p).target,
        signedTopCoefficient x d n hn (capComplexDLinear x d n hn 3 a) p z ∂volume :=
  nativeTrace_single_actual_chart x d n hn (actualSC02 x d n hn) ⟨_,h⟩ p hs

#print axioms SC03_local_actual_D_uses_SC02
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
