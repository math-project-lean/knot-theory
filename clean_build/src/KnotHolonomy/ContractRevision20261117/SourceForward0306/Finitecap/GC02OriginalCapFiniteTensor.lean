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

private theorem actualDoubleTensorAtlasClasses {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_, _, _, _, _, _, _, _, _, hA, _, hK, hT, _⟩ := H
  exact ⟨hA,hK,hT⟩

theorem originalCap_finiteTensor {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    :
    let W := actualGC01Data x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (actualDoubleTensorAtlasClasses W).1
    letI := (actualDoubleTensorAtlasClasses W).2.1
    letI := (actualDoubleTensorAtlasClasses W).2.2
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
  exact exists_actualDouble_finiteTensor (actualGC01Data x d n hn)

#print axioms originalCap_finiteTensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
