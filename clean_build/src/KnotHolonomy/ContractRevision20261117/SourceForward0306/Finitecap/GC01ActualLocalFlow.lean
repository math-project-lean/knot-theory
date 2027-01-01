import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFiniteExtension
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteCutoff
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Actual local Euclidean ODE at each original boundary chart. Its field is
constructed from the SAME normalized native vector field by finite reflection
and compact cutoff. This does not yet identify or patch native positive flows. -/
theorem actualInwardChart_localEuclidean_flow (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn)
    (N : ℕ) (hN : 1 ≤ N) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∃ v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ∃ K : NNReal, ∃ hK : LipschitzWith K v,
        ContDiff ℝ (N : WithTop ℕ∞) v ∧ HasCompactSupport v ∧
        v =ᶠ[nhdsWithin ((modelWithCornersEuclideanHalfSpace 4)
          ((chartAt (EuclideanHalfSpace 4) p) p)) (range (modelWithCornersEuclideanHalfSpace 4))]
          actualInwardEuclideanChartVector x d n hn p ∧
        ContDiff ℝ (N : WithTop ℕ∞)
          (fun z : EuclideanSpace ℝ (Fin 4) × ℝ => ODE.globalSolution v hK z.1 z.2) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
  obtain ⟨V,hV,hqV,hg,heq⟩ := actualInwardChart_finite_extension x d n hn p hp N
  obtain ⟨v,hv,hc,hvg⟩ := localFinite_compact_supported_extension hV hqV hg
  have hVev : ∀ᶠ z in nhds q, z ∈ V := hV.mem_nhds hqV
  have hnear : v =ᶠ[nhdsWithin q (range I)] actualInwardEuclideanChartVector x d n hn p := by
    filter_upwards [hvg.filter_mono nhdsWithin_le_nhds,
      hVev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzV hzI
    exact hz.trans (heq ⟨hzV,hzI⟩)
  have hnonzero : (N : WithTop ℕ∞) ≠ 0 := by
    have hnat : N ≠ 0 := Nat.ne_zero_of_lt (lt_of_lt_of_le Nat.zero_lt_one hN)
    exact_mod_cast hnat
  obtain ⟨K,hK⟩ := hv.lipschitzWith_of_hasCompactSupport hc hnonzero
  refine ⟨v,K,hK,hv,hc,hnear,?_⟩
  exact globalSolution_contDiff_finiteOrder v hK (by exact_mod_cast hN) hv

#print axioms actualInwardChart_localEuclidean_flow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
