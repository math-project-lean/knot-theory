import GeometryMetricTrace
import GeometryIntrinsicMetric

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram

/-- Every genuine orthonormal basis has the same inverse-Gram contraction;
this is basis algebra and imposes no new geometric premise on actual charts. -/
theorem orthonormalBasis_inverseGram
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (g : E →L[ℝ] E →L[ℝ] ℝ)
    (b c : Module.Basis (Fin r) ℝ E)
    (hc : ∀ j k, g (c j) (c k) = if j = k then 1 else 0) :
    (metricGram b g)⁻¹ = b.toMatrix c * (b.toMatrix c).transpose := by
  have hgc : LinearMap.BilinForm.toMatrix c g.toBilinForm = 1 := by
    ext j k
    simpa only [LinearMap.BilinForm.toMatrix_apply,ContinuousLinearMap.toBilinForm_apply,
      Matrix.one_apply] using hc j k
  have hG : metricGram b g = (c.toMatrix b).transpose * c.toMatrix b := by
    have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix c b g.toBilinForm
    have he : LinearMap.BilinForm.toMatrix b g.toBilinForm = metricGram b g := by
      ext j k
      simp only [LinearMap.BilinForm.toMatrix_apply,ContinuousLinearMap.toBilinForm_apply,metricGram,Matrix.of_apply]
    simpa only [hgc,he,Matrix.mul_one] using h.symm
  have hi : (c.toMatrix b)⁻¹ = b.toMatrix c :=
    Matrix.inv_eq_left_inv (b.toMatrix_mul_toMatrix_flip c)
  rw [hG,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv,hi]

theorem orthonormalBasis_inverseGram_entry
    {r : ℕ} (g : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ)
    (c : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)))
    (hc : ∀ j k, g (c j) (c k) = if j = k then 1 else 0)
    (j k : Fin r) :
    (∑ s : Fin r, NativeFiniteJets.orderedFrameCoordinates c j s *
      NativeFiniteJets.orderedFrameCoordinates c k s) =
    (metricGram (EuclideanSpace.basisFun (Fin r) ℝ).toBasis g)⁻¹ j k := by
  rw [orthonormalBasis_inverseGram g (EuclideanSpace.basisFun (Fin r) ℝ).toBasis c hc]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Module.Basis.toMatrix_apply,
    NativeFiniteJets.orderedFrameCoordinates]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
