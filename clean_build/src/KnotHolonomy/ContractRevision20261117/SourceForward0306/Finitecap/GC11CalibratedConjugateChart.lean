import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11NativePositiveChart
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem calibrated_chart_conjugation (J : E ≃L[ℝ] V) (R : E →L[ℝ] E) (f : V → V)
    (z : E) (s : ℝ) (hf : DifferentiableAt ℝ f (J z))
    (p : 0 < (fderiv ℝ f (J z)).det) (r : 0 < R.det * s) :
    0 < (fderiv ℝ (fun y => R (J.symm (f (J y)))) z).det * s := by
  have hd := (((R.hasFDerivAt.comp _ J.symm.toContinuousLinearMap.hasFDerivAt).comp _ hf.hasFDerivAt).comp z
    J.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => R (J.symm (f (J y)))) z = _ at hd
  rw [hd]
  let A := fderiv ℝ f (J z)
  change 0 < LinearMap.det ((((R.toLinearMap.comp J.symm.toLinearMap).comp A.toLinearMap).comp J.toLinearMap)) * s
  have eq : (((R.toLinearMap.comp J.symm.toLinearMap).comp A.toLinearMap).comp J.toLinearMap) =
      R.toLinearMap.comp ((J.symm.toLinearMap.comp A.toLinearMap).comp J.toLinearMap) := rfl
  rw [eq,LinearMap.det_comp]
  have conj := LinearMap.det_conj A.toLinearMap J.symm.toLinearEquiv
  change LinearMap.det ((J.symm.toLinearMap.comp A.toLinearMap).comp J.toLinearMap) = A.det at conj
  rw [conj]
  change 0 < A.det at p
  change 0 < R.toLinearMap.det*s at r
  nlinarith [mul_pos p r]
theorem corrected_star_image (J : E ≃L[ℝ] V) (R : E →L[ℝ] E) (S : Set V)
    (h : StarConvex ℝ 0 S) : StarConvex ℝ 0 ((fun v => R (J.symm v)) '' S) := by
  intro z hz a b ha hb hab
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨a • 0 + b • v,h hv ha hb hab,by simp⟩
#print axioms calibrated_chart_conjugation
#print axioms corrected_star_image
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
