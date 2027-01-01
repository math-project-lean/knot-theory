import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCalibratedLocalCollarChart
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

/-- Finite SAME-map local inverse charts covering the entire original boundary,
with ONE produced time below every retained chart time. These are actual
collar charts, not an assumed good cover or arbitrary smooth atlas. -/
theorem actualGlobalFlow_finite_calibrated_collar_charts (x : TargetSpectralPoint)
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
      ∃ C : (p : actualBoundary x d n hn) → CalibratedLocalBoundaryFlowChart (actualBoundary x d n hn) γ p.val
        (actualFilledPointCalibration x d n hn p.val),
      ∃ s : Finset (actualBoundary x d n hn),
      actualBoundary x d n hn ⊆ ⋃ p ∈ s, (C p).domain ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ A ∧ ∀ p ∈ s, δ ≤ (C p).time := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro γ A hA hc hi hd
  let C := fun p : actualBoundary x d n hn =>
    Classical.choice (actualGlobalFlow_local_calibrated_chart x d n hn p.val p.property γ A hA hc hi hd)
  have hcover : actualBoundary x d n hn ⊆ ⋃ p : actualBoundary x d n hn, (C p).domain := by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,(C ⟨b,hb⟩).center_mem⟩
  obtain ⟨s,hsc⟩ := (actualBoundary_compact x d n hn).elim_finite_subcover
    (fun p => (C p).domain) (fun p => (C p).domain_open) hcover
  obtain ⟨a,ha,hac⟩ := finite_positive_common_bound s (fun p => (C p).time)
    (fun p _ => (C p).time_pos)
  exact ⟨C,s,hsc,min A a,lt_min hA ha,min_le_left _ _,
    fun p hp => le_trans (min_le_right _ _) (hac p hp)⟩

#print axioms actualGlobalFlow_finite_calibrated_collar_charts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
