import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15CurvatureDefect
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15NativeLast

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance nativeDefectEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance nativeDefectEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


def producedFrame (Q : ActualModelEnd) : Model 4 → ActualModelEnd :=
  fun x => nativeFourCoordinateFrame S hS p z (x,Q)

/-- All-slot curvature defect of the actually produced original native frame.
The only hypotheses are original S,hS, an actual source point, and an actual
invertible initial frame. Actual curvature is retained on the right side. -/
theorem actual_frame_curvature_defect
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : AdjointModel ≃L[ℝ] AdjointModel)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (v w : Model 4) :
    covariantDerivative (actualReferenceCoverCoefficients S hS p)
        (covariantDerivative (actualReferenceCoverCoefficients S hS p)
          (producedFrame S hS p z Q.toContinuousLinearMap) w) v x -
      covariantDerivative (actualReferenceCoverCoefficients S hS p)
        (covariantDerivative (actualReferenceCoverCoefficients S hS p)
          (producedFrame S hS p z Q.toContinuousLinearMap) v) w x =
      (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) x v w).comp
        (producedFrame S hS p z Q.toContinuousLinearMap x) := by
  let D := GG14Data.ofActual S hS p z hz
  have hF : ContDiffOn ℝ ∞ (producedFrame S hS p z Q.toContinuousLinearMap)
      (fixedNativeBox z D.clockRadius) := (consumeActualTransport S hS p z D Q).native_smooth
  have hB := (actualReferenceCoverCoefficients_smooth S hS p).mono D.native_source
  exact covariantDerivative_commutator _ _ D.native_open hB hF x hx v w

/-- Actual last covariant derivative is ZERO, not an assumed parallel frame. -/
theorem actual_frame_last_covariant_zero
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : AdjointModel ≃L[ℝ] AdjointModel)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) :
    covariantDerivative (actualReferenceCoverCoefficients S hS p)
      (producedFrame S hS p z Q.toContinuousLinearMap)
      (EuclideanSpace.basisFun (Fin 4) ℝ 3) x = 0 := by
  let D := GG14Data.ofActual S hS p z hz
  let a := (nativeClockHomeomorph z).symm x
  have ha : a ∈ fixedClockBox D.clockRadius := fixedNativeBox_inverse_mem hx
  have hn : ‖a‖ < D.clockRadius := by simpa [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  have habs : |a 3| < D.clockRadius :=
    lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a 3) hn
  have ht : a 3 ∈ Ioo (-2*D.clockRadius) (2*D.clockRadius) := by
    have hpos := D.clockRadius_pos
    have hab := abs_lt.mp habs
    constructor <;> linarith
  have hpoint : coordinatePath (coordinateVertex z a 3) 3 (a 3) = x := by
    rw [← nativeClock_last_line z a (a 3),Function.update_eq_self]
    exact (nativeClockHomeomorph z).apply_symm_apply x
  have hF : ContDiffOn ℝ ∞ (producedFrame S hS p z Q.toContinuousLinearMap)
      (fixedNativeBox z D.clockRadius) := (consumeActualTransport S hS p z D Q).native_smooth
  have hFd := ((hF.contDiffAt (D.native_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hFp : HasFDerivAt (producedFrame S hS p z Q.toContinuousLinearMap)
      (fderiv ℝ (producedFrame S hS p z Q.toContinuousLinearMap) x)
      (coordinatePath (coordinateVertex z a 3) 3 (a 3)) := by
    rw [hpoint]
    exact hFd
  have hc := hFp.comp_hasDerivAt (a 3)
    (coordinatePath_hasDerivAt (coordinateVertex z a 3) 3 (a 3))
  have ho := actual_native_last_direction_ODE S hS p z hz Q.toContinuousLinearMap a ha (a 3) ht
  have he := hc.unique ho
  change fderiv ℝ (producedFrame S hS p z Q.toContinuousLinearMap) x
      (EuclideanSpace.basisFun (Fin 4) ℝ 3) = _ at he
  simp only [coordinateCoefficient,hpoint,ContinuousLinearMap.neg_comp] at he
  unfold covariantDerivative
  rw [he]
  simp only [producedFrame,neg_add_cancel]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_frame_curvature_defect
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_frame_last_covariant_zero
