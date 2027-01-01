import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DenseOrientationExtension
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledProjectionNeighborhood
open SourceActualCapLocalNativeTube SourceActualCapNormalCharts SourceActualCapContractibleCharts

/-- Actual punctured normal disk is dense in the SAME full disk. -/
theorem puncturedNormalDisk_dense (r : ℝ) :
    Dense {v : ball (0 : E2) r | v.val ≠ 0} := by
  change Dense ((Subtype.val : ball (0 : E2) r → E2) ⁻¹' ({0} : Set E2)ᶜ)
  exact (dense_compl_singleton (0 : E2)).preimage isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap

/-- No axis is removed from the original carrier: its unbranched portion
is proved dense using the actual full native chart maps and their zero fibre. -/
theorem actualOriginalCover_dense (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) :
    Dense (range (capCoverInclusion x d n)) := by
  intro z
  cases z with
  | inl a => exact subset_closure (mem_range_self a)
  | inr p =>
    let D : Set (CapFullChartDomain x d p) := {a | a.2.val ≠ 0}
    have hd : Dense D := by
      have h := (dense_univ : Dense (univ : Set (capContractibleChart x d p))).prod
        (puncturedNormalDisk_dense (capLocalNativeRadius x d))
      have he : (univ : Set (capContractibleChart x d p)) ×ˢ
          {v : ball (0 : E2) (capLocalNativeRadius x d) | v.val ≠ 0} = D := by
        ext a
        simp only [mem_prod,mem_univ,true_and]
        rfl
      rwa [he] at h
    have hs : D ⊆ (capFullChartMap x d n p) ⁻¹' closure (range (capCoverInclusion x d n)) := by
      intro a ha
      apply subset_closure
      change ∃ y, capCoverInclusion x d n y = capFullChartMap x d n p a
      unfold capFullChartMap
      rw [dif_neg ha]
      exact ⟨_,rfl⟩
    have hc : IsClosed ((capFullChartMap x d n p) ⁻¹' closure (range (capCoverInclusion x d n))) :=
      isClosed_closure.preimage (capFullChartMap_continuous x d n p)
    have hp := closure_minimal hs hc (hd (capFullChartAnchor x d p))
    change capFullChartMap x d n p (capFullChartAnchor x d p) ∈
      closure (range (capCoverInclusion x d n)) at hp
    rwa [capFullChart_anchor] at hp

#print axioms puncturedNormalDisk_dense
#print axioms actualOriginalCover_dense
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
