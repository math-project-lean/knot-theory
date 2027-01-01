import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ReflectionExtension
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartTaylor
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

/-- Every finite order has an explicitly reflected extension of the SAME
original normalized inward field at each original boundary point. The domains
may depend on N; no common all-N radius or C∞ extension is claimed. -/
theorem actualInwardChart_finite_extension (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) (N : ℕ) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∃ V : Set (EuclideanSpace ℝ (Fin 4)), IsOpen V ∧
      (modelWithCornersEuclideanHalfSpace 4) ((chartAt (EuclideanHalfSpace 4) p) p) ∈ V ∧
      ContDiffOn ℝ (N : WithTop ℕ∞)
        (finiteReflectionExtension4 N (actualInwardEuclideanChartVector x d n hn p)) V ∧
      EqOn (finiteReflectionExtension4 N (actualInwardEuclideanChartVector x d n hn p))
        (actualInwardEuclideanChartVector x d n hn p)
        (V ∩ range (modelWithCornersEuclideanHalfSpace 4)) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  obtain ⟨U,hU,hpU,hf⟩ := actualInwardChart_finiteTaylor_neighborhood x d n hn p hp N
  have hr : range I = positiveHalf4 := by
    ext z
    constructor
    · rintro ⟨q,hq⟩
      exact hq ▸ q.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  have hzero : (I ((chartAt (EuclideanHalfSpace 4) p) p)).ofLp 0 = 0 := by
    have hb := (ModelWithCorners.isBoundaryPoint_iff).mp
      ((actualBoundary_model_readback x d n hn p).mp hp)
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    exact hb.symm
  have hf' := hf
  rw [hr] at hf'
  have hext := finiteReflectionExtension4_hasTaylor N hU hf'
  refine ⟨reflectionDomain4 N U,reflectionDomain4_open N hU,
    reflectionDomain4_boundary N hpU hzero,hext.contDiffOn,?_⟩
  intro z hz
  have hpos : 0 ≤ z.ofLp 0 := by
    have hh := hz.2
    rw [hr] at hh
    exact hh
  exact if_pos hpos

#print axioms actualInwardChart_finite_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
