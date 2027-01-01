import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualInjectiveBoundaryFlow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualGlobalFlowSmoothness
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarNeighborhood
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactFlowOpenSlice
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- A SAME original native smooth boundary flow with an OPEN positive collar
image and a containing compact closed embedded tube. All radii, embedding,
smoothness and openness are outputs of the actual construction. -/
theorem actualBoundary_open_smooth_collar (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∃ a : ℝ, 0 < a ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ a ∧
      ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      Topology.IsClosedEmbedding (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Icc 0 a) => γ z.val) ∧
      ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ γ
        (actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ∧
      IsOpen (γ '' (actualBoundary x d n hn ×ˢ Set.Ico 0 ε)) ∧
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) ∧
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Icc 0 a,
        actualBoundaryDefiningCandidate x d n hn (γ (b,t)) = t) ∧
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 ε,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 ε) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let I := modelWithCornersEuclideanHalfSpace 4
  obtain ⟨A,hA,γ,hc,hinj,hi,hd,hr⟩ := actualBoundary_injective_native_flow x d n hn
  obtain ⟨δ,hδ,hδA,hsmooth⟩ := actualGlobalFlow_uniformly_smooth x d n hn γ A hA hc hi hd
  let a := δ/2
  have ha : 0 < a := by dsimp [a]; positivity
  have haδ : a < δ := by dsimp [a]; linarith
  have haA : a < A := lt_of_lt_of_le haδ hδA
  have htime : Set.Icc 0 a ⊆ Set.Ico 0 A := fun t ht => ⟨ht.1,lt_of_le_of_lt ht.2 haA⟩
  have htime' : Set.Ico 0 a ⊆ Set.Ico 0 A := fun t ht => htime ⟨ht.1,ht.2.le⟩
  have hca : ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 a) :=
    hc.mono (fun z hz => ⟨hz.1,htime' hz.2⟩)
  have hda : ∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 a,
      HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s)) (Set.Ico 0 a) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ (b,t)))) :=
    fun b hb t ht => (hd b hb t (htime' ht)).mono htime'
  have hN : ∀ b ∈ actualBoundary x d n hn,
      γ '' (actualBoundary x d n hn ×ˢ Set.Icc 0 a) ∈ nhds b := by
    intro b hb
    exact Filter.mem_of_superset (actualGlobalFlow_image_mem_nhds x d n hn b hb γ a ha hca hi hda)
      (image_mono (fun z hz => ⟨hz.1,hz.2.1,hz.2.2.le⟩))
  have hrcont : Continuous (actualBoundaryDefiningCandidate x d n hn) :=
    (actualBoundaryDefiningCandidate_smooth x d n hn).continuous
  obtain ⟨ε,hε,hεa,hopen⟩ := compact_flow_open_slice (actualBoundary x d n hn)
    (actualBoundary_compact x d n hn) γ a ha hca hi (actualBoundaryDefiningCandidate x d n hn)
    hrcont (fun b hb t ht => hr b hb t (htime ht)) hN
  let K := actualBoundary x d n hn ×ˢ Set.Icc 0 a
  have hK : IsCompact K := (actualBoundary_compact x d n hn).prod isCompact_Icc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hsub : K ⊆ actualBoundary x d n hn ×ˢ Set.Ico 0 A := fun z hz => ⟨hz.1,htime hz.2⟩
  have hcK : Continuous (fun z : K => γ z.val) := continuousOn_iff_continuous_restrict.mp (hc.mono hsub)
  have hiK : Injective (fun z : K => γ z.val) := fun z w h =>
    Subtype.ext (hinj (hsub z.property) (hsub w.property) h)
  have htε : Set.Ico 0 ε ⊆ Set.Ico 0 A :=
    fun t ht => ⟨ht.1,lt_trans (lt_of_lt_of_le ht.2 hεa) haA⟩
  refine ⟨a,ha,ε,hε,hεa,γ,hcK.isClosedEmbedding hiK,?_,hopen,hi,
    (fun b hb t ht => hr b hb t (htime ht)),?_⟩
  · exact hsmooth.mono (fun z hz => ⟨hz.1,hz.2.1,lt_trans (lt_of_lt_of_le hz.2.2 hεa) haδ⟩)
  · intro b hb t ht
    exact (hd b hb t (htε ht)).mono htε

#print axioms actualBoundary_open_smooth_collar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
