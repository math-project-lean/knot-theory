import OriginalOutgoingNativeBudget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel

theorem originalOutgoingCompactFamilyTube
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x)
    (m : ℕ) (q : Fin m → ℝ → CapSmoothFullDomain x d p)
    (a b : CapSmoothFullDomain x d p) (K : Set E2) (hK : IsCompact K)
    (inside : K ⊆ Metric.ball (0:E2) (capLocalNativeRadius x d))
    (bounded : ∀ i t,(q i t).2.val∈K) :
    ∃ R : ℝ, 0<R ∧
      (∀ i,∀ u : outgoingParameterTube R, (q i u.val.2).2.val+u.val.1 ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) ∧
      (∀ u : outgoingParameterTube R, a.2.val+Real.smoothTransition u.val.2 • u.val.1 ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) ∧
      (∀ u : outgoingParameterTube R, b.2.val+Real.smoothTransition u.val.2 • u.val.1 ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) := by
  let J := insert a.2.val (insert b.2.val K)
  have hj : IsCompact J := (hK.insert b.2.val).insert a.2.val
  have ji : ∀ v∈J, ‖v‖<capLocalNativeRadius x d := by
    intro v hv
    have hi : v∈Metric.ball (0:E2) (capLocalNativeRadius x d) := by
      rcases hv with rfl | hv
      · exact a.2.property
      rcases hv with rfl | hv
      · exact b.2.property
      · exact inside hv
    simpa only [Metric.mem_ball,dist_zero_right] using hi
  obtain ⟨R,hr,hR⟩ := compactNormal_uniformTranslationRadius J hj id continuousOn_id (capLocalNativeRadius x d) ji
  have un (u : outgoingParameterTube R) : ‖u.val.1‖<R := by
    have h : u.val.1∈Metric.ball (0:E2) R := u.property
    simpa only [Metric.mem_ball,dist_zero_right] using h
  have sn (u : outgoingParameterTube R) : ‖Real.smoothTransition u.val.2 • u.val.1‖<R := by
    calc
      ‖Real.smoothTransition u.val.2 • u.val.1‖ = Real.smoothTransition u.val.2 * ‖u.val.1‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      _ ≤ 1*‖u.val.1‖ := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)
      _ < R := by simpa only [one_mul] using un u
  refine ⟨R,hr,?_,?_,?_⟩
  · intro i u
    exact hR _ (Or.inr (Or.inr (bounded i u.val.2))) _ (un u)
  · intro u
    exact hR _ (Or.inl rfl) _ (sn u)
  · intro u
    exact hR _ (Or.inr (Or.inl rfl)) _ (sn u)
#print axioms originalOutgoingCompactFamilyTube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
