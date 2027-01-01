import KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingNormalOrientation001
import KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingPositiveWinding

/-! The same actual incoming tube has winding +1 in the unchanged
coordinate-positive original normal chart. The existing derivative-error
radius and homotopy are reused; their former ± conclusion is resolved
by the actual original ambient/surface positive-normal convention. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingPositiveWinding001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalWinding
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceOriginalIncomingNormalOrientation001 SourceOriginalOutgoingPositiveWinding

variable {K : Representative} {d : ImmersedDisk K}

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

theorem actualOriginalIncomingNormalComplexDerivative_positive
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint (d := d) false z)
    0 < (realMatrix (originalEndNormalComplexDerivative S.completion C false z)).det := by
  dsimp only
  rw [originalEndNormalComplexDerivative_determinant]
  exact actualOriginalIncomingEndNormalTransition_positive S hS hPositive z hz

theorem exists_actualOriginalIncomingNormal_positive_winding
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint (d := d) false z)
    let f := originalEndNormalComplexMap S.completion C false z
    let J := originalEndNormalComplexDerivative S.completion C false z
    ∃ hJ : (realMatrix J).det ≠ 0, ∃ R : ℝ, 0<R ∧
      ∃ (hc : ContinuousOn f (Metric.ball (0 : ℂ) R))
        (he : ∀ w : ℂ, ‖w‖<R → ‖f w-J w‖≤(linearGap J/2)*‖w‖),
        ∀ (r : ℝ) (hr : 0<r) (hrR : r<R),
          Nonempty ((derivativeCircleMap f J hJ R r hr hrR hc he).Homotopy
            (linearCircleMap J hJ r hr)) ∧
          FundamentalGroup.mapOfEq
            (basedDirectionMap (derivativeCircleMap f J hJ R r hr hrR hc he))
            (basedDirectionMap_one _) positiveClass=positiveClass := by
  obtain ⟨hJ,R,hR,hc,he,hout⟩ := exists_actualOriginalEndNormal_winding S hS false z hz
  refine ⟨hJ,R,hR,hc,he,?_⟩
  intro r hr hrR
  refine ⟨(hout r hr hrR).1,?_⟩
  exact positive_derivative_circle_winding _ _
    (actualOriginalIncomingNormalComplexDerivative_positive S hS hPositive z hz)
    R r hr hrR hc he

end KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingPositiveWinding001
