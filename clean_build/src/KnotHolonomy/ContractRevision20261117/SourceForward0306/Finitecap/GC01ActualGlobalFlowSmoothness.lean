import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualLocalFlowSmoothness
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

/-- The SAME global native flow is jointly C-infinity on the entire original
boundary times one uniform positive interval. Finite compact subcover and
locality of smoothness supply the common time; this is not assumed. -/
theorem actualGlobalFlow_uniformly_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) (A : ℝ), 0 < A →
      ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 A) →
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) →
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 A,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 A) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ A ∧ ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞
        γ (actualBoundary x d n hn ×ˢ Set.Ico 0 δ) := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro γ A hA hc hi hd
  have hloc (p : actualBoundary x d n hn) :=
    actualGlobalFlow_locally_smooth x d n hn p.val p.property γ A hA hc hi hd
  choose U hU hpU a ha hs using hloc
  have hcover : actualBoundary x d n hn ⊆ ⋃ p : actualBoundary x d n hn, U p := by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hpU ⟨b,hb⟩⟩
  obtain ⟨s,hsc⟩ := (actualBoundary_compact x d n hn).elim_finite_subcover U hU hcover
  obtain ⟨b,hb,hba⟩ := finite_positive_common_bound s a (fun p _ => ha p)
  let δ := min A b
  have hδ : 0 < δ := lt_min hA hb
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  intro z hz
  rcases mem_iUnion.mp (hsc hz.1) with ⟨p,hp⟩
  rcases mem_iUnion.mp hp with ⟨hps,hzp⟩
  have hδa : δ ≤ a p := le_trans (min_le_right _ _) (hba p hps)
  have htime : Set.Ico 0 δ ⊆ Set.Ico 0 (a p) :=
    fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 hδa⟩
  have hlocal : ((U p ∩ actualBoundary x d n hn) ×ˢ Set.Ico 0 (a p)) ∈
      nhdsWithin z (actualBoundary x d n hn ×ˢ Set.Ico 0 δ) := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨{w : CapFilledCarrier x d n × ℝ | w.1 ∈ U p},
      ((hU p).preimage continuous_fst).mem_nhds hzp,?_⟩
    intro w hw
    exact ⟨⟨hw.1,hw.2.1⟩,htime hw.2.2⟩
  exact (hs p z ⟨⟨hzp,hz.1⟩,htime hz.2⟩).mono_of_mem_nhdsWithin hlocal

#print axioms actualGlobalFlow_uniformly_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
