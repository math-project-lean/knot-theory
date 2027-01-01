import KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
import KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalWinding

/-! The same actual outgoing tube has winding +1 in the unchanged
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

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingPositiveWinding
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalWinding
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceOriginalOutgoingNormalOrientation

variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

theorem originalEndNormalComplexDerivative_determinant
    (C : AdaptedNormalChart G) (side : Bool) (z : Model 2) :
    let N := endNormalTransitionInFrame G C (originalEndTube (d := d)) side z
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    (realMatrix (originalEndNormalComplexDerivative G C side z)).det=
      (N (e 0)) 0 * (N (e 1)) 1 - (N (e 0)) 1 * (N (e 1)) 0 := by
  let N := endNormalTransitionInFrame G C (originalEndTube (d := d)) side z
  have h1 : Complex.orthonormalBasisOneI.repr (1 : ℂ)=EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply,EuclideanSpace.basisFun_apply]
  have hI : Complex.orthonormalBasisOneI.repr Complex.I=EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply,EuclideanSpace.basisFun_apply]
  have hre (v : Model 2) : (Complex.orthonormalBasisOneI.repr.symm v).re=v 0 := by
    have h := congrArg (fun w : Model 2 => w 0) (Complex.orthonormalBasisOneI.repr.apply_symm_apply v)
    simpa [Complex.orthonormalBasisOneI_repr_apply] using h
  have him (v : Model 2) : (Complex.orthonormalBasisOneI.repr.symm v).im=v 1 := by
    have h := congrArg (fun w : Model 2 => w 1) (Complex.orthonormalBasisOneI.repr.apply_symm_apply v)
    simpa [Complex.orthonormalBasisOneI_repr_apply] using h
  have hJ (w : ℂ) : originalEndNormalComplexDerivative G C side z w=
      Complex.orthonormalBasisOneI.repr.symm (N (Complex.orthonormalBasisOneI.repr w)) := rfl
  dsimp only
  simp only [realMatrix,Matrix.det_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    hJ,h1,hI,hre,him]
  change (N (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 *
      (N (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
      (N (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 *
      (N (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = _
  ring

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

theorem actualOriginalOutgoingNormalComplexDerivative_positive
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
    0 < (realMatrix (originalEndNormalComplexDerivative S.completion C true z)).det := by
  dsimp only
  rw [originalEndNormalComplexDerivative_determinant]
  exact actualOriginalOutgoingEndNormalTransition_positive S hS hPositive z hz

theorem exists_actualOriginalOutgoingNormal_positive_winding
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
    let f := originalEndNormalComplexMap S.completion C true z
    let J := originalEndNormalComplexDerivative S.completion C true z
    ∃ hJ : (realMatrix J).det ≠ 0, ∃ R : ℝ, 0<R ∧
      ∃ (hc : ContinuousOn f (Metric.ball (0 : ℂ) R))
        (he : ∀ w : ℂ, ‖w‖<R → ‖f w-J w‖≤(linearGap J/2)*‖w‖),
        ∀ (r : ℝ) (hr : 0<r) (hrR : r<R),
          Nonempty ((derivativeCircleMap f J hJ R r hr hrR hc he).Homotopy
            (linearCircleMap J hJ r hr)) ∧
          FundamentalGroup.mapOfEq
            (basedDirectionMap (derivativeCircleMap f J hJ R r hr hrR hc he))
            (basedDirectionMap_one _) positiveClass=positiveClass := by
  obtain ⟨hJ,R,hR,hc,he,hout⟩ := exists_actualOriginalEndNormal_winding S hS true z hz
  refine ⟨hJ,R,hR,hc,he,?_⟩
  intro r hr hrR
  refine ⟨(hout r hr hrR).1,?_⟩
  exact positive_derivative_circle_winding _ _
    (actualOriginalOutgoingNormalComplexDerivative_positive S hS hPositive z hz)
    R r hr hrR hc he

end KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingPositiveWinding
