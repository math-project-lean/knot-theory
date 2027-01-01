import Physical707BoundaryModelNeighborhood
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem cutoffModelSegment_derivative (u v : E) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (cutoffModelSegment u v) t 1 =
      deriv Real.smoothTransition t • (v-u) := by
  have sm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := (((sm.differentiable (by simp)) t).hasDerivAt.smul_const (v-u)).const_add u
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (cutoffModelSegment u v) t 1=_
  rw [fderiv_apply_one_eq_deriv]
  exact h.deriv

theorem cutoffChartSegment_velocity (e : PartialEquiv M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target) {C : Set E}
    (cv : Convex ℝ C) (sub : C⊆e.target) {u v : E} (hu : u∈C) (hv : v∈C) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) I (cutoffChartSegment e u v) t 1 =
      mfderivWithin 𝓘(ℝ,E) I e.symm e.target (cutoffModelSegment u v t)
        (deriv Real.smoothTransition t • (v-u)) := by
  have mem := sub (cutoffModelSegment_mem cv hu hv t)
  have si := (hi _ mem).mdifferentiableWithinAt (by simp)
  have sl := ((cutoffModelSegment_smooth u v) t).mdifferentiableAt (by simp)
  have maps : univ⊆(cutoffModelSegment u v) ⁻¹' e.target := fun s _=>sub (cutoffModelSegment_mem cv hu hv s)
  have h := mfderivWithin_comp t si sl.mdifferentiableWithinAt maps (uniqueMDiffWithinAt_univ 𝓘(ℝ,ℝ))
  rw [mfderivWithin_univ,mfderivWithin_univ] at h
  have hvv := congrArg (fun L=>L 1) h
  change mfderiv 𝓘(ℝ,ℝ) I (cutoffChartSegment e u v) t 1 =
    mfderivWithin 𝓘(ℝ,E) I e.symm e.target (cutoffModelSegment u v t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (cutoffModelSegment u v) t 1) at hvv
  rw [cutoffModelSegment_derivative] at hvv
  exact hvv
#print axioms cutoffModelSegment_derivative
#print axioms cutoffChartSegment_velocity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
