import KnotHolonomy.ContractRevision20261109.SourceActualDeckCurvature

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33AxisAlgebra

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The value of an alternating two-slot tensor on an oriented plane is multiplied
by the determinant of the change in the two vectors. This lemma will be applied
to the actual curvature supplied by GG32, not to an independently chosen array. -/
theorem alternating_plane_change
    (B : E →L[ℝ] E →L[ℝ] V) (u v : E)
    (hu : B u u = 0) (hv : B v v = 0) (hvu : B v u = -B u v)
    (a b c d : ℝ) :
    B (a • u + b • v) (c • u + d • v) = (a * d - b * c) • B u v := by
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_add, smul_smul, hu, hv, hvu,
    smul_zero, smul_neg, zero_add, add_zero]
  simpa only [sub_eq_add_neg, mul_comm, add_comm] using (sub_smul (a * d) (b * c) (B u v)).symm

/-- Covariance yields fixedness on a tangent pair fixed by the same deck
linear map. The application must use the actual GG32 covariance equation. -/
theorem tangent_pair_fixed
    (B : E →L[ℝ] E →L[ℝ] V) (rho : V → V) (D : E → E)
    (hcov : ∀ u v, rho (B u v) = B (D u) (D v))
    (u v : E) (hu : D u = u) (hv : D v = v) : rho (B u v) = B u v := by
  rw [hcov, hu, hv]

/-- The normal basis need not be pointwise fixed: its oriented two-plane is.
The final theorem will instantiate all inputs with the same physical chart. -/
theorem oriented_normal_pair_fixed
    (B : E →L[ℝ] E →L[ℝ] V) (rho : V → V) (D : E → E)
    (hcov : ∀ u v, rho (B u v) = B (D u) (D v))
    (u v : E) (hu : B u u = 0) (hv : B v v = 0) (hvu : B v u = -B u v)
    (a b c d : ℝ) (hDu : D u = a • u + b • v) (hDv : D v = c • u + d • v)
    (hdet : a * d - b * c = 1) : rho (B u v) = B u v := by
  rw [hcov, hDu, hDv, alternating_plane_change B u v hu hv hvu, hdet, one_smul]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33AxisAlgebra
