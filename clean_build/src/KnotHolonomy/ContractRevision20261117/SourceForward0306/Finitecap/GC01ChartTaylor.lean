import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartSmooth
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

theorem halfspace_smooth_ambient_domain
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (EuclideanHalfSpace 4)} (hD : IsOpen D)
    {f : EuclideanHalfSpace 4 → F}
    (hf : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ F) ∞ f D) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U ∧
      (modelWithCornersEuclideanHalfSpace 4) ⁻¹' U = D ∧
      ContDiffOn ℝ ∞ (f ∘ (modelWithCornersEuclideanHalfSpace 4).symm)
        (U ∩ range (modelWithCornersEuclideanHalfSpace 4)) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  obtain ⟨U,hU,hUD⟩ := (isOpen_induced_iff
    (f := (Subtype.val : EuclideanHalfSpace 4 → EuclideanSpace ℝ (Fin 4)))).mp hD
  have hpre : I ⁻¹' U = D := hUD
  refine ⟨U,hU,hpre,?_⟩
  have hi := (I.contMDiffOn_symm (n := ∞)).mono
    (show U ∩ range I ⊆ range I from inter_subset_right)
  exact (hf.comp hi (by
    intro z hz
    rw [←hpre]
    change I (I.symm z) ∈ U
    rw [I.right_inv hz.2]
    exact hz.1)).contDiffOn

def actualInwardEuclideanChartVector (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  actualInwardChartVector x d n hn p ∘ (modelWithCornersEuclideanHalfSpace 4).symm

/-- The original native field supplies actual finite Taylor data on a genuine
ambient-open neighborhood intersected with the halfspace. -/
theorem actualInwardChart_finiteTaylor_neighborhood (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) (N : ℕ) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∃ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U ∧
      (modelWithCornersEuclideanHalfSpace 4) ((chartAt (EuclideanHalfSpace 4) p) p) ∈ U ∧
      HasFTaylorSeriesUpToOn (N : WithTop ℕ∞) (actualInwardEuclideanChartVector x d n hn p)
        (ftaylorSeriesWithin ℝ (actualInwardEuclideanChartVector x d n hn p)
          (U ∩ range (modelWithCornersEuclideanHalfSpace 4)))
        (U ∩ range (modelWithCornersEuclideanHalfSpace 4)) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  obtain ⟨U,hU,hpre,hf⟩ := halfspace_smooth_ambient_domain
    (actualInwardChartDomain_open x d n hn p) (actualInwardChartVector_smoothOn x d n hn p)
  refine ⟨U,hU,?_,?_⟩
  · have hc := actualInwardChartDomain_boundary_center x d n hn p hp
    rw [←hpre] at hc
    exact hc
  · have hu : UniqueDiffOn ℝ (U ∩ range I) := by
      rw [Set.inter_comm]
      exact I.uniqueDiffOn.inter hU
    exact (hf.of_le (show (N : WithTop ℕ∞) ≤ ∞ by simp)).ftaylorSeriesWithin hu

#print axioms halfspace_smooth_ambient_domain
#print axioms actualInwardChart_finiteTaylor_neighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
