import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15DefectODE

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
local instance defectPathEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance defectPathEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem covariantDerivative_smoothOn
    (B : ActualCoverCoefficients) (F : Model 4 → ActualModelEnd)
    {U : Set (Model 4)} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hF : ContDiffOn ℝ ∞ F U) (v : Model 4) :
    ContDiffOn ℝ ∞ (covariantDerivative B F v) U := by
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  change ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x v + (B x v).comp (F x)) U
  exact (hDF.clm_apply contDiffOn_const).add
    ((hB.clm_apply contDiffOn_const).clm_comp hF)

/-- Scalar-time ODE for the actual frame's other directional defects along
the actual native final-coordinate path. RHS retains actual curvature. -/
theorem actual_defect_last_path_hasDerivAt
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : AdjointModel ≃L[ℝ] AdjointModel)
    (a : Fin 4 → ℝ) (t : ℝ)
    (hy : coordinatePath (coordinateVertex z a 3) 3 t ∈
      fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (v : Model 4) :
    HasDerivAt
      (fun τ => covariantDerivative (actualReferenceCoverCoefficients S hS p)
        (producedFrame S hS p z Q.toContinuousLinearMap) v
          (coordinatePath (coordinateVertex z a 3) 3 τ))
      ((coordinateCoefficient S hS p 3 (coordinateVertex z a 3,t)).comp
        (covariantDerivative (actualReferenceCoverCoefficients S hS p)
          (producedFrame S hS p z Q.toContinuousLinearMap) v
            (coordinatePath (coordinateVertex z a 3) 3 t)) -
        (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p)
          (coordinatePath (coordinateVertex z a 3) 3 t) v
          (EuclideanSpace.basisFun (Fin 4) ℝ 3)).comp
          (producedFrame S hS p z Q.toContinuousLinearMap
            (coordinatePath (coordinateVertex z a 3) 3 t))) t := by
  let D := GG14Data.ofActual S hS p z hz
  let B := actualReferenceCoverCoefficients S hS p
  let F := producedFrame S hS p z Q.toContinuousLinearMap
  let y := coordinatePath (coordinateVertex z a 3) 3 t
  have hF : ContDiffOn ℝ ∞ F (fixedNativeBox z D.clockRadius) :=
    (consumeActualTransport S hS p z D Q).native_smooth
  have hB := (actualReferenceCoverCoefficients_smooth S hS p).mono D.native_source
  have hR := covariantDerivative_smoothOn B F D.native_open hB hF v
  have hd := ((hR.contDiffAt (D.native_open.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hc := hd.comp_hasDerivAt t
    (coordinatePath_hasDerivAt (coordinateVertex z a 3) 3 t)
  have he := actual_frame_defect_last_ODE S hS p z hz Q y hy v
  change fderiv ℝ (covariantDerivative B F v) y
      (EuclideanSpace.basisFun (Fin 4) ℝ 3) = _ at he
  rw [he] at hc
  simpa only [Function.comp_def,B,F,y,coordinateCoefficient,ContinuousLinearMap.neg_comp] using hc

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.covariantDerivative_smoothOn
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_defect_last_path_hasDerivAt
