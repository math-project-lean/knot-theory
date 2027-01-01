import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open Geometry.GG13NativeEndChart Geometry.GG13FundamentalRegularity
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scalarFormProjection : (E→L[ℝ]Matrix2)→L[ℝ](E→L[ℝ]ℝ) :=
  (ContinuousLinearMap.compL ℝ E Matrix2 ℝ) cartanScalar

def scalarCoordinate (A : E→E→L[ℝ]Matrix2) (x : E) : E→L[ℝ]ℝ := scalarFormProjection (A x)

/-- Algebraic derivative bridge: flatness plus actual commuting values gives
closedness of the extracted scalar form. Internal Euclidean lemma only. -/
theorem scalarCoordinate_closed (A : E→E→L[ℝ]Matrix2) (x : E)
    (hA : DifferentiableAt ℝ A x)
    (hc : ∀v w, matrixFormCurvature A x v w=0)
    (hm : ∀v w, A x v*A x w=A x w*A x v) (v w : E) :
    fderiv ℝ (scalarCoordinate A) x v w=fderiv ℝ (scalarCoordinate A) x w v := by
  have hd := (scalarFormProjection (E := E)).hasFDerivAt.comp x hA.hasFDerivAt
  have he := hc v w
  simp only [matrixFormCurvature,hm v w,sub_self,add_zero] at he
  have hs := congrArg cartanScalar (sub_eq_zero.mp he)
  rw [show fderiv ℝ (scalarCoordinate A) x =
    (scalarFormProjection (E := E)).comp (fderiv ℝ A x) from hd.fderiv]
  exact hs

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actualBoundaryPullback_values_commute (hAb : EndpointIndexContracts.AbelianBoundary S)
    (side : Bool) (g : Model 4→KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (x v w : Model 4) :
    coordinatePullback (𝓡 3) (S.boundary side).val g x v *
      coordinatePullback (𝓡 3) (S.boundary side).val g x w =
    coordinatePullback (𝓡 3) (S.boundary side).val g x w *
      coordinatePullback (𝓡 3) (S.boundary side).val g x v := by
  rw [coordinatePullback_apply,coordinatePullback_apply]
  exact originalBoundary_values_commute S hAb side (g x) _ _

/-- Actual ALL-point physical end chart scalar closedness from original hAb.
No new closedness, potential, period, or parallel-frame SOURCE premise. -/
theorem actualNativeEndScalar_closed (hAb : EndpointIndexContracts.AbelianBoundary S)
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀x∈nativeEndChartDomain S side q, ∀v w : Model 4,
      fderiv ℝ (scalarCoordinate (coordinatePullback (𝓡 3) (S.boundary side).val
        (nativeEndChartBoundary S side anchor q))) x v w =
      fderiv ℝ (scalarCoordinate (coordinatePullback (𝓡 3) (S.boundary side).val
        (nativeEndChartBoundary S side anchor q))) x w v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro x hx v w
  apply scalarCoordinate_closed
  · exact ((original_native_end_coefficient_smooth S side anchor q).contDiffAt
      ((nativeEndChartDomain_open S side q).mem_nhds hx)).differentiableAt (by simp)
  · exact original_native_end_matrix_curvature_zero S hAb side anchor q x hx
  · exact actualBoundaryPullback_values_commute S hAb side _ x
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary.scalarCoordinate_closed
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary.actualNativeEndScalar_closed
