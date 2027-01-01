import KnotHolonomy.ContractRevision20261109.SourceActualCapChartMetric

/-! Polarization constructs the original bilinear tensor's SmoothMetric.
This is used below by actual seam metrics; no global metric is postulated. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Manifold Function Set
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ContractRevision20261110.SourceSmoothMetricFromQuadratic001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualCapChartMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]

def smoothMetricOfQuadratic
    (g : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ)
    (hsym : ∀ p v w, g p v w = g p w v)
    (hpos : ∀ p v, v ≠ 0 → 0 < g p v v)
    (hquad : ContMDiff (𝓡 n).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 n) M => g z.proj z.2 z.2)) :
    SmoothMetric (n := n) M where
  tensor := g
  symmetric := hsym
  positive := hpos
  coefficients_smooth a i j := by
    have hc (w : Model n) :=
      (hquad.comp_contMDiffOn (chartVector_smooth a w)).contDiffOn
    have h := (((hc (EuclideanSpace.basisFun (Fin n) ℝ i + EuclideanSpace.basisFun (Fin n) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin n) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin n) ℝ j))).div_const 2
    apply h.congr
    intro z hz
    simp only [Function.comp_apply, chartFrame, map_add, add_apply]
    rw [hsym _
      (mfderiv 𝓘(ℝ,Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm z
        ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin n) ℝ j)))
      (mfderiv 𝓘(ℝ,Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm z
        ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin n) ℝ i)))]
    ring

theorem smoothMetricOfQuadratic_tensor
    (g : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ)
    (hsym : ∀ p v w, g p v w = g p w v)
    (hpos : ∀ p v, v ≠ 0 → 0 < g p v v)
    (hquad : ContMDiff (𝓡 n).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 n) M => g z.proj z.2 z.2)) :
    (smoothMetricOfQuadratic g hsym hpos hquad).tensor = g := rfl

#print axioms smoothMetricOfQuadratic
#print axioms smoothMetricOfQuadratic_tensor
end KnotHolonomy.ContractRevision20261110.SourceSmoothMetricFromQuadratic001
