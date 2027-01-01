import Physical707BoundaryPhysicalBound
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem boundaryConvexCompactIntrinsicUpperBound
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : PartialEquiv M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (ud : UniqueMDiffOn 𝓘(ℝ,E) e.target)
    (C : Set E) (hc : IsCompact C) (cv : Convex ℝ C) (sub : C⊆e.target) :
    ∃ K : ℝ,0<K ∧ ∀ u∈C,∀ v∈C,
      (∫ t in (0:ℝ)..1,ambientSpeed I G (cutoffChartSegment e u v) t) ≤ K*‖v-u‖ ∧
      ambientIntrinsic I G univ (e.symm u) (e.symm v) ≤ ENNReal.ofReal (K*‖v-u‖) := by
  obtain ⟨K,hk,bound⟩ := boundaryPullbackPhysicalBound I G cg e hi ud C hc sub
  have sm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have cd : Continuous (fun t : ℝ=>‖deriv Real.smoothTransition t‖) := (sm.continuous_deriv (by simp)).norm
  obtain ⟨B,hB⟩ := (isCompact_Icc.image cd).bddAbove
  let D := max B 1
  have hd : 0<D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have db : ∀ t∈Icc (0:ℝ) 1,‖deriv Real.smoothTransition t‖≤D := by
    intro t ht
    exact (hB ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  refine ⟨K*D,mul_pos hk hd,?_⟩
  intro u hu v hv
  have reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 (cutoffChartSegment e u v) t :=
    fun t _=>((cutoffChartSegment_smooth I e hi cv sub hu hv) t).of_le (by simp)
  have cs : ContinuousOn (ambientSpeed I G (cutoffChartSegment e u v)) (Icc (0:ℝ) 1) :=
    Real.continuous_sqrt.comp_continuousOn (cg.comp_continuousOn (ambientVelocity_continuousOn I _ reg))
  have point : ∀ t∈Icc (0:ℝ) 1,ambientSpeed I G (cutoffChartSegment e u v) t≤(K*D)*‖v-u‖ := by
    intro t ht
    change Real.sqrt (G (cutoffChartSegment e u v t)
      (mfderiv 𝓘(ℝ,ℝ) I (cutoffChartSegment e u v) t 1)
      (mfderiv 𝓘(ℝ,ℝ) I (cutoffChartSegment e u v) t 1)) ≤ _
    rw [cutoffChartSegment_velocity I e hi cv sub hu hv t]
    have bh := bound _ (cutoffModelSegment_mem cv hu hv t) (deriv Real.smoothTransition t • (v-u))
    rw [norm_smul] at bh
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (db t ht) (norm_nonneg (v-u))) hk.le
    exact bh.trans (by simpa only [mul_assoc] using hh)
  have integ : (∫ t in (0:ℝ)..1,ambientSpeed I G (cutoffChartSegment e u v) t) ≤ (K*D)*‖v-u‖ := by
    have h := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) zero_le_one
      (cs.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const point
    simpa using h
  refine ⟨integ,?_⟩
  have h : ambientIntrinsic I G univ (cutoffChartSegment e u v 0) (cutoffChartSegment e u v 1) ≤
      ENNReal.ofReal (∫ t in (0:ℝ)..1,ambientSpeed I G (cutoffChartSegment e u v) t) := by
    unfold ambientIntrinsic
    exact iInf_le (fun l : {j : ℝ // ambientPathLength I G univ (cutoffChartSegment e u v 0) (cutoffChartSegment e u v 1) j}=>ENNReal.ofReal l.val)
      ⟨_,ambientPathLength.leg _ reg (fun _ _=>mem_univ _)⟩
  simpa [cutoffChartSegment,cutoffModelSegment,Real.smoothTransition.zero,Real.smoothTransition.one] using h.trans (ENNReal.ofReal_le_ofReal integ)
#print axioms boundaryConvexCompactIntrinsicUpperBound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
