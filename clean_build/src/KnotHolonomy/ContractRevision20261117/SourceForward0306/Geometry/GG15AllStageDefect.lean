import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15ActivePrefix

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
local instance allStageEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance allStageEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem covariant_defect_directional_evolution
    (B : ActualCoverCoefficients) (F : Model 4 → ActualModelEnd)
    {U : Set (Model 4)} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hF : ContDiffOn ℝ ∞ F U) (w : Model 4)
    (hzero : ∀ y ∈ U, covariantDerivative B F w y = 0)
    (x : Model 4) (hx : x ∈ U) (v : Model 4) :
    fderiv ℝ (covariantDerivative B F v) x w =
      -(B x w).comp (covariantDerivative B F v x) -
      (actualCoverCurvatureOperator B x v w).comp (F x) := by
  have hnear : covariantDerivative B F w =ᶠ[𝓝 x] (fun _ => 0) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => hzero y hy)
  have hfirst : covariantDerivative B (covariantDerivative B F w) v x = 0 := by
    change fderiv ℝ (covariantDerivative B F w) x v +
      (B x v).comp (covariantDerivative B F w x) = 0
    rw [hnear.fderiv_eq]
    have hc : HasFDerivAt (fun _ : Model 4 => (0 : ActualModelEnd))
        (0 : Model 4 →L[ℝ] ActualModelEnd) x := hasFDerivAt_const 0 x
    rw [hc.fderiv]
    simp only [ContinuousLinearMap.zero_apply,hzero x hx,
      ContinuousLinearMap.comp_zero,add_zero]
  have hcomm := covariantDerivative_commutator B F hU hB hF x hx v w
  rw [hfirst] at hcomm
  change 0 - (fderiv ℝ (covariantDerivative B F v) x w +
      (B x w).comp (covariantDerivative B F v x)) =
      (actualCoverCurvatureOperator B x v w).comp (F x) at hcomm
  have hs : fderiv ℝ (covariantDerivative B F v) x w +
      (B x w).comp (covariantDerivative B F v x) =
      -((actualCoverCurvatureOperator B x v w).comp (F x)) :=
    neg_eq_iff_eq_neg.mp (by simpa only [zero_sub] using hcomm)
  calc
    _ = (fderiv ℝ (covariantDerivative B F v) x w +
      (B x w).comp (covariantDerivative B F v x)) -
      (B x w).comp (covariantDerivative B F v x) := by abel
    _ = -((actualCoverCurvatureOperator B x v w).comp (F x)) -
      (B x w).comp (covariantDerivative B F v x) := by rw [hs]
    _ = _ := by abel

/-- All four intermediate ACTUAL frame defects have their exact original
curvature forcing. The zero current derivative is produced, not a premise. -/
theorem actual_all_stage_defect_directional
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (k : Fin 4)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (v : Model 4) :
    fderiv ℝ (covariantDerivative (actualPrefixCoefficients S hS p z (k.val+1))
      (nativePrefixFrame S hS p z Q (k.val+1)) v) x
      (EuclideanSpace.basisFun (Fin 4) ℝ k) =
      -(actualPrefixCoefficients S hS p z (k.val+1) x
        (EuclideanSpace.basisFun (Fin 4) ℝ k)).comp
        (covariantDerivative (actualPrefixCoefficients S hS p z (k.val+1))
          (nativePrefixFrame S hS p z Q (k.val+1)) v x) -
      (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p)
        (affineNativeMap z (nativePrefixLinear (k.val+1)) x)
        (nativePrefixLinear (k.val+1) v)
        (EuclideanSpace.basisFun (Fin 4) ℝ k)).comp
        (nativePrefixFrame S hS p z Q (k.val+1) x) := by
  let D := GG14Data.ofActual S hS p z hz
  have h := covariant_defect_directional_evolution
    (actualPrefixCoefficients S hS p z (k.val+1))
    (nativePrefixFrame S hS p z Q (k.val+1))
    D.native_open (actualPrefixCoefficients_smooth S hS p z hz (k.val+1))
    (actual_nativePrefixFrame_smooth S hS p z hz Q (k.val+1))
    (EuclideanSpace.basisFun (Fin 4) ℝ k)
    (fun y hy => actual_prefix_current_covariant_zero S hS p z hz Q k y hy) x hx v
  rw [actualPrefixCoefficients_curvature S hS p z hz (k.val+1) x hx v
    (EuclideanSpace.basisFun (Fin 4) ℝ k), nativePrefixLinear_basis] at h
  simpa only [show k.val < k.val+1 by omega,if_true] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_all_stage_defect_directional
