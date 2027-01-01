import Physical705ChartPhysicalBound
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem chartConvexCompactIntrinsicUpperBound
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : OpenPartialHomeomorph M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (C : Set E) (hc : IsCompact C) (cv : Convex ℝ C) (sub : C⊆e.target) :
    ∃ K : ℝ,0<K ∧ ∀ u∈C,∀ v∈C,
      (∫ t in (0:ℝ)..1,ambientSpeed I G (chartSegment e u v) t) ≤ K*‖v-u‖ ∧
      ambientIntrinsic I G univ (e.symm u) (e.symm v) ≤ ENNReal.ofReal (K*‖v-u‖) := by
  obtain ⟨K,hk,bound⟩ := chartPullbackPhysicalBound I G cg e hi C hc sub
  refine ⟨K,hk,?_⟩
  intro u hu v hv
  have reg := chartSegment_smooth I e hi cv sub hu hv
  have cs : ContinuousOn (ambientSpeed I G (chartSegment e u v)) (Icc (0:ℝ) 1) :=
    Real.continuous_sqrt.comp_continuousOn (cg.comp_continuousOn (ambientVelocity_continuousOn I _ reg))
  have point : ∀ t∈Icc (0:ℝ) 1,ambientSpeed I G (chartSegment e u v) t≤K*‖v-u‖ := by
    intro t ht
    change Real.sqrt (G (chartSegment e u v t)
      (mfderiv 𝓘(ℝ,ℝ) I (chartSegment e u v) t 1)
      (mfderiv 𝓘(ℝ,ℝ) I (chartSegment e u v) t 1)) ≤ _
    rw [chartSegment_velocity I e hi cv sub hu hv t ht]
    exact bound _ (cv.add_smul_sub_mem hu hv ht) _
  have integ : (∫ t in (0:ℝ)..1,ambientSpeed I G (chartSegment e u v) t) ≤ K*‖v-u‖ := by
    have h := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) zero_le_one
      (cs.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const point
    simpa using h
  refine ⟨integ,?_⟩
  have h : ambientIntrinsic I G univ (chartSegment e u v 0) (chartSegment e u v 1) ≤
      ENNReal.ofReal (∫ t in (0:ℝ)..1,ambientSpeed I G (chartSegment e u v) t) := by
    unfold ambientIntrinsic
    exact iInf_le (fun l : {j : ℝ // ambientPathLength I G univ (chartSegment e u v 0) (chartSegment e u v 1) j}=>ENNReal.ofReal l.val)
      ⟨_,ambientPathLength.leg _ reg (fun _ _=>mem_univ _)⟩
  simpa [chartSegment] using h.trans (ENNReal.ofReal_le_ofReal integ)
#print axioms chartConvexCompactIntrinsicUpperBound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
