import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15NativeDefect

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
local instance defectODEEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance defectODEEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


/-- The OTHER coordinate defects obey an actual inhomogeneous linear ODE
in the final coordinate, with precisely the actual original curvature forcing.
This identity does not use, and does not claim, strict-tail Cartan zero. -/
theorem actual_frame_defect_last_ODE
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : AdjointModel ≃L[ℝ] AdjointModel)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (v : Model 4) :
    fderiv ℝ (covariantDerivative (actualReferenceCoverCoefficients S hS p)
      (producedFrame S hS p z Q.toContinuousLinearMap) v) x
        (EuclideanSpace.basisFun (Fin 4) ℝ 3) =
      -(actualReferenceCoverCoefficients S hS p x (EuclideanSpace.basisFun (Fin 4) ℝ 3)).comp
        (covariantDerivative (actualReferenceCoverCoefficients S hS p)
          (producedFrame S hS p z Q.toContinuousLinearMap) v x) -
      (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) x v
        (EuclideanSpace.basisFun (Fin 4) ℝ 3)).comp
        (producedFrame S hS p z Q.toContinuousLinearMap x) := by
  let D := GG14Data.ofActual S hS p z hz
  let B := actualReferenceCoverCoefficients S hS p
  let F := producedFrame S hS p z Q.toContinuousLinearMap
  let w := EuclideanSpace.basisFun (Fin 4) ℝ 3
  have hzero : ∀ y ∈ fixedNativeBox z D.clockRadius, covariantDerivative B F w y = 0 :=
    fun y hy => actual_frame_last_covariant_zero S hS p z hz Q y hy
  have hnear : covariantDerivative B F w =ᶠ[𝓝 x] (fun _ => 0) :=
    Filter.eventually_of_mem (D.native_open.mem_nhds hx) (fun y hy => hzero y hy)
  have hfirst : covariantDerivative B (covariantDerivative B F w) v x = 0 := by
    change fderiv ℝ (covariantDerivative B F w) x v +
      (B x v).comp (covariantDerivative B F w x) = 0
    rw [hnear.fderiv_eq]
    have hc : HasFDerivAt (fun _ : Model 4 => (0 : ActualModelEnd))
        (0 : Model 4 →L[ℝ] ActualModelEnd) x := hasFDerivAt_const 0 x
    rw [hc.fderiv]
    simp only [ContinuousLinearMap.zero_apply,hzero x hx,
      ContinuousLinearMap.comp_zero,add_zero]
  have hcomm := actual_frame_curvature_defect S hS p z hz Q x hx v w
  change covariantDerivative B (covariantDerivative B F w) v x -
      covariantDerivative B (covariantDerivative B F v) w x =
      (actualCoverCurvatureOperator B x v w).comp (F x) at hcomm
  rw [hfirst] at hcomm
  change 0 - (fderiv ℝ (covariantDerivative B F v) x w +
      (B x w).comp (covariantDerivative B F v x)) =
      (actualCoverCurvatureOperator B x v w).comp (F x) at hcomm
  have hs : fderiv ℝ (covariantDerivative B F v) x w +
      (B x w).comp (covariantDerivative B F v x) =
      -((actualCoverCurvatureOperator B x v w).comp (F x)) :=
    neg_eq_iff_eq_neg.mp (by simpa only [zero_sub] using hcomm)
  change fderiv ℝ (covariantDerivative B F v) x w =
    -(B x w).comp (covariantDerivative B F v x) -
      (actualCoverCurvatureOperator B x v w).comp (F x)
  calc
    _ = (fderiv ℝ (covariantDerivative B F v) x w +
      (B x w).comp (covariantDerivative B F v x)) -
      (B x w).comp (covariantDerivative B F v x) := by abel
    _ = -((actualCoverCurvatureOperator B x v w).comp (F x)) -
      (B x w).comp (covariantDerivative B F v x) := by rw [hs]
    _ = _ := by abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_frame_defect_last_ODE
