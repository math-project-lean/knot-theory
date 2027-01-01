import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02FiniteSeedTensor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02FiniteChartGram
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualData
noncomputable section
set_option autoImplicit false
open Set Bundle Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

abbrev DoubleCoordinates := (Fin 3 → ℝ) × ℝ
abbrev DoubleModel := modelWithCornersSelf ℝ DoubleCoordinates

/-- Keep the actual double's original product-norm chart model. Pull back the
Euclidean seed by the retained four-dimensional linear splitting. -/
def doubleSeed : DoubleCoordinates →L[ℝ] DoubleCoordinates →L[ℝ] ℝ :=
  (innerSL ℝ (E := EuclideanSpace ℝ (Fin 4))).bilinearComp
    tangentNormalSplit4.symm.toContinuousLinearMap tangentNormalSplit4.symm.toContinuousLinearMap

theorem doubleSeed_symm (u v : DoubleCoordinates) : doubleSeed u v = doubleSeed v u := by
  simp [doubleSeed, ContinuousLinearMap.bilinearComp_apply, real_inner_comm]

theorem doubleSeed_pos (v : DoubleCoordinates) (hv : v ≠ 0) : 0 < doubleSeed v v := by
  have h : tangentNormalSplit4.symm v ≠ 0 := by
    intro z
    apply hv
    exact tangentNormalSplit4.symm.injective (z.trans tangentNormalSplit4.symm.map_zero.symm)
  simpa [doubleSeed, ContinuousLinearMap.bilinearComp_apply] using (real_inner_self_pos.mpr h)

private theorem actualAtlasClasses {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_, _, _, _, _, _, _, _, _, hA, _, hK, hT, _⟩ := H
  exact ⟨hA,hK,hT⟩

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

/-- An actual finite symmetric positive tensor on W's literal double, with
operator-valued smooth coordinate representations in W's original atlas. -/
theorem exists_actualDouble_finiteTensor {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) :
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (actualAtlasClasses W).1
    letI := (actualAtlasClasses W).2.1
    letI := (actualAtlasClasses W).2.2
    ∃ (t : Finset M) (w : SmoothPartitionOfUnity t DoubleModel M univ),
      w.IsSubordinate (fun i : t => (chartAt DoubleCoordinates i.val).source) ∧
      (∀ (p : M) (u v : TangentSpace DoubleModel p),
        finiteSeedTensor DoubleModel doubleSeed w p u v = finiteSeedTensor DoubleModel doubleSeed w p v u) ∧
      (∀ (p : M) (v : TangentSpace DoubleModel p), v ≠ 0 →
        0 < finiteSeedTensor DoubleModel doubleSeed w p v v) ∧
      (∀ a : M, ContMDiffOn DoubleModel 𝓘(ℝ, DoubleCoordinates →L[ℝ] DoubleCoordinates →L[ℝ] ℝ) ∞
        (fun p =>
          let σ := (trivializationAt DoubleCoordinates (TangentSpace DoubleModel) a).symmL ℝ p
          (σ.precomp ℝ).comp ((finiteSeedTensor DoubleModel doubleSeed w p).comp σ))
        (chartAt DoubleCoordinates a).source) := by
  dsimp only
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (actualAtlasClasses W).1
  letI := (actualAtlasClasses W).2.1
  letI := (actualAtlasClasses W).2.2
  obtain ⟨t, w, hw⟩ := exists_finite_chart_partition_model DoubleModel (M := M)
  exact ⟨t, w, hw, finiteSeedTensor_symm DoubleModel doubleSeed w doubleSeed_symm,
    finiteSeedTensor_pos DoubleModel doubleSeed w doubleSeed_pos hw,
    finiteSeedTensor_chart_smooth DoubleModel doubleSeed w hw⟩

#print axioms exists_actualDouble_finiteTensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
