import KnotHolonomy.Dots.Development.GaugeGeometry.NativePathTransport
import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointDerivative
import KnotHolonomy.Dots.Development.ReferenceConnection.MeridianHolonomy

/-!
# Native adjoint parallel transport along the actual knot meridian

The curve, cutoff reference form and fundamental SU2 transport are the actual
previously constructed objects on the frozen knot complement. Their genuine
matrix ODE induces a unique native adjoint-parallel section with any prescribed
su2 initial value. The SU2 endpoint and its adjoint image are kept distinct.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The actual fundamental SU2 meridian transport is smooth in the existing
matrix norm, as a specialization of the original explicit plane transport. -/
theorem meridianTransport_matrix_contDiff (omega : ℝ) (s : Circle) :
    ContDiff ℝ ∞ (fun t => (meridianTransport omega s t : Matrix2)) := by
  exact ((planeTransportMatrix_contDiff omega 0).of_le (by simp)).comp
    ((meridianPlaneLift_contDiff s).sub contDiff_const)

/-- The actual meridian ODE is upgraded to a genuine derivative assertion;
its derivative and geometric tangent are not supplied as abstract witnesses. -/
theorem meridianTransport_reference_hasDerivAt (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K)
    (s : Circle) (t : ℝ) :
    HasDerivAt (fun a => (meridianTransport omega s a : Matrix2))
      (-(referenceConnection K omega (meridianCurve K r hr hrR s t)
        (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t) *
        (meridianTransport omega s t : Matrix2))) t := by
  apply ((meridianTransport_matrix_contDiff omega s).differentiable (by simp) t).hasDerivAt.congr_deriv
  exact eq_neg_of_add_eq_zero_left
    (meridianTransport_reference_parallel_equation K omega r hr hrR hinner s t)

/-- The native connection along the actual meridian, literally pulling back
the already constructed reference tangent form on the actual complement. -/
def referenceMeridianNativeAdjointConnection (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle) :
    CovariantDerivative 𝓘(ℝ, ℝ) su2 (Bundle.Trivial ℝ su2) :=
  curveNativeAdjointConnection (𝓡 3) (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (meridianCurve K r hr hrR s)

/-- All geometric smoothness hypotheses are discharged for this actual
native connection along the meridian. -/
theorem referenceMeridianNativeAdjointConnection_contMDiff (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (referenceMeridianNativeAdjointConnection K omega r hr hrR s) ∞ :=
  curveNativeAdjointConnection_contMDiff (𝓡 3) _ _ (referenceConnection_contMDiff K omega)
    _ (meridianCurve_contMDiff K r hr hrR s)

/-- The actual su2 adjoint-parallel section is genuinely smooth in the
inherited su2 norm, by the proved matrix-inclusion regularity bridge. -/
theorem meridianAdjointTransport_contDiff (omega : ℝ) (s : Circle) (X : su2) :
    ContDiff ℝ ∞ (fun t => adjointLinear (meridianTransport omega s t) X) := by
  rw [← contMDiff_iff_contDiff]
  apply (su2_contMDiff_iff_inclusion (I := 𝓘(ℝ, ℝ)) _).mpr
  exact (adjointGaugeField_contDiff (fun _ : ℝ => (X : Matrix2))
    (meridianTransport omega s) contDiff_const (meridianTransport_matrix_contDiff omega s)).contMDiff

/-- The actual fundamental meridional transport induces a native parallel
adjoint section for every actual su2 initial value. -/
theorem meridianAdjointTransport_native_parallel (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K)
    (s : Circle) (X : su2) (t : ℝ) :
    referenceMeridianNativeAdjointConnection K omega r hr hrR s
      (fun a => adjointLinear (meridianTransport omega s a) X) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = 0 :=
  curveNativeAdjointConnection_parallel (𝓡 3) _ _ _ _ X t
    (meridianTransport_reference_hasDerivAt K omega r hr hrR hinner s t)

/-- Exact identity initial data for the adjoint image of actual SU2 transport. -/
theorem meridianAdjointTransport_initial (omega : ℝ) (s : Circle) (X : su2) :
    adjointLinear (meridianTransport omega s 0) X = X := by
  rw [meridianTransport_zero, adjointLinear_one]
  rfl

/-- The adjoint endpoint is the adjoint image of the separately retained
actual fundamental meridional SU2 holonomy. No converse is asserted. -/
theorem meridianAdjointTransport_endpoint (omega : ℝ) (s : Circle) (X : su2) :
    adjointLinear (meridianTransport omega s 1) X =
      adjointLinear (deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0))) X := by
  rw [meridianTransport_one]

/-- Every differentiable native parallel section along the actual small
meridian is exactly the actual transported initial value at every time. -/
theorem referenceMeridianNative_parallel_solution_formula (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K)
    (s : Circle) (σ : ℝ → su2) (hσ : Differentiable ℝ σ)
    (hparallel : ∀ t, referenceMeridianNativeAdjointConnection K omega r hr hrR s σ t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = 0) (t : ℝ) :
    σ t = adjointLinear (meridianTransport omega s t) (σ 0) :=
  curveNativeAdjointConnection_solution_formula (𝓡 3) _ _ _ _ σ
    (meridianTransport_reference_hasDerivAt K omega r hr hrR hinner s)
    hσ hparallel 0 (meridianTransport_zero omega s) t

/-- Native adjoint holonomy is uniquely the adjoint image of the exact
existing SU2 meridian holonomy, for every differentiable parallel section. -/
theorem referenceMeridianNative_holonomy_unique (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K)
    (s : Circle) (σ : ℝ → su2) (hσ : Differentiable ℝ σ)
    (hparallel : ∀ t, referenceMeridianNativeAdjointConnection K omega r hr hrR s σ t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = 0) :
    σ 1 = adjointLinear (deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0))) (σ 0) := by
  rw [referenceMeridianNative_parallel_solution_formula K omega r hr hrR hinner s σ hσ hparallel 1,
    meridianTransport_one]

end KnotHolonomy.Dots.Development.GaugeGeometry
