import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualDoubleFiniteTensor
noncomputable section
set_option autoImplicit false
open Set Bundle Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel


abbrev BoundaryCoordinates := Fin 3 → ℝ
abbrev BoundaryModel := modelWithCornersSelf ℝ BoundaryCoordinates

def boundaryInclusionCLM : BoundaryCoordinates →L[ℝ] DoubleCoordinates :=
  (ContinuousLinearMap.id ℝ BoundaryCoordinates).prod 0

def boundarySeed : BoundaryCoordinates →L[ℝ] BoundaryCoordinates →L[ℝ] ℝ :=
  doubleSeed.bilinearComp boundaryInclusionCLM boundaryInclusionCLM

private theorem boundarySeed_symm (u v : BoundaryCoordinates) : boundarySeed u v = boundarySeed v u :=
  doubleSeed_symm _ _

private theorem boundarySeed_pos (v : BoundaryCoordinates) (hv : v ≠ 0) : 0 < boundarySeed v v := by
  apply doubleSeed_pos
  intro h
  apply hv
  exact congrArg Prod.fst h

/-- The partition is constructed for the specified compact atlas, not supplied as a metric input. -/
private theorem exists_finite_chart_partition_model
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M] :
    ∃ (t : Finset M) (w : SmoothPartitionOfUnity t I M univ),
      w.IsSubordinate (fun i : t => (chartAt H i.val).source) := by
  classical
  have hcov : (univ : Set M) ⊆ ⋃ a : M, (chartAt H a).source := fun p _ =>
    mem_iUnion.mpr ⟨p,mem_chart_source H p⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun a : M => (chartAt H a).open_source) hcov
  refine ⟨t,?_⟩
  apply SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ (fun i : t => (chartAt H i.val).source) (fun i => (chartAt H i.val).open_source)
  intro p hp
  obtain ⟨a,ha⟩ := mem_iUnion.mp (ht hp)
  obtain ⟨ha,hp⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨⟨a,ha⟩,hp⟩


/-- The tangential factor h_B is constructed on the actual compact boundary
with its own original three-dimensional atlas; it is not an input metric. -/
theorem exists_actualBoundary_finiteTensor {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n} :
    let M := actualBoundary x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace M := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    ∃ (t : Finset M) (w : SmoothPartitionOfUnity t BoundaryModel M univ),
      w.IsSubordinate (fun i : t => (chartAt BoundaryCoordinates i.val).source) ∧
      (∀ (p : M) (u v : TangentSpace BoundaryModel p),
        finiteSeedTensor BoundaryModel boundarySeed w p u v = finiteSeedTensor BoundaryModel boundarySeed w p v u) ∧
      (∀ (p : M) (v : TangentSpace BoundaryModel p), v ≠ 0 →
        0 < finiteSeedTensor BoundaryModel boundarySeed w p v v) ∧
      (∀ a : M, ContMDiffOn BoundaryModel 𝓘(ℝ, BoundaryCoordinates →L[ℝ] BoundaryCoordinates →L[ℝ] ℝ) ∞
        (fun p =>
          let σ := (trivializationAt BoundaryCoordinates (TangentSpace BoundaryModel) a).symmL ℝ p
          (σ.precomp ℝ).comp ((finiteSeedTensor BoundaryModel boundarySeed w p).comp σ))
        (chartAt BoundaryCoordinates a).source) := by
  dsimp only
  let M := actualBoundary x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace M := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  obtain ⟨t, w, hw⟩ := exists_finite_chart_partition_model BoundaryModel (M := M)
  exact ⟨t,w,hw, finiteSeedTensor_symm BoundaryModel boundarySeed w boundarySeed_symm,
    finiteSeedTensor_pos BoundaryModel boundarySeed w boundarySeed_pos hw,
    finiteSeedTensor_chart_smooth BoundaryModel boundarySeed w hw⟩

#print axioms exists_actualBoundary_finiteTensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
