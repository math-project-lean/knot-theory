import Physical707CutoffVelocity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem boundaryPullbackPhysicalBound
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : PartialEquiv M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (ud : UniqueMDiffOn 𝓘(ℝ,E) e.target)
    (C : Set E) (hc : IsCompact C) (sub : C⊆e.target) :
    ∃ K : ℝ,0<K ∧ ∀ q∈C,∀ w : E,
      Real.sqrt (G (e.symm q) (mfderivWithin 𝓘(ℝ,E) I e.symm e.target q w) (mfderivWithin 𝓘(ℝ,E) I e.symm e.target q w)) ≤ K*‖w‖ := by
  have ct := hi.continuousOn_tangentMapWithin (by simp : (1:ℕ∞ω)≤∞) ud
  let D := C ×ˢ Metric.sphere (0:E) 1
  have compact : IsCompact D := hc.prod (isCompact_sphere _ _)
  let F := fun z : E × E => tangentMapWithin 𝓘(ℝ,E) I e.symm e.target ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E)).symm z)
  have cf : ContinuousOn F D := ct.comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E)).symm.continuous.continuousOn (fun z hz=>sub hz.1)
  let speed := fun z : E × E=>Real.sqrt (G (F z).proj (F z).2 (F z).2)
  have cs : ContinuousOn speed D := Real.continuous_sqrt.comp_continuousOn (cg.comp_continuousOn cf)
  obtain ⟨B,hB⟩ := (compact.image_of_continuousOn cs).bddAbove
  let K := max B 1
  have hk : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K,hk,?_⟩
  intro q hq w
  by_cases zero : w=0
  · simp [zero]
  have hnorm := norm_pos_iff.mpr zero
  let u := ‖w‖⁻¹ • w
  have unit : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,hnorm.ne']
  have mem : (q,u)∈D := ⟨hq,by simpa [Metric.mem_sphere,dist_zero_right] using unit⟩
  have bound : speed (q,u)≤K := (hB ⟨(q,u),mem,rfl⟩).trans (le_max_left _ _)
  let v₀ := mfderivWithin 𝓘(ℝ,E) I e.symm e.target q u
  change Real.sqrt (G (e.symm q) v₀ v₀)≤K at bound
  have rep : mfderivWithin 𝓘(ℝ,E) I e.symm e.target q w=‖w‖ • v₀ := by
    dsimp [v₀,u]
    rw [map_smul,smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
  rw [rep]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  nlinarith only [mul_le_mul_of_nonneg_left bound (norm_nonneg w)]

#print axioms boundaryPullbackPhysicalBound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
