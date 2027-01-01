import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15AllStageDefect
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15DefectPath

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
local instance allStagePathEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance allStagePathEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem coordinateVertex_update_before (a : Fin 4 → ℝ) (k : Fin 4)
    (t : ℝ) (m : ℕ) (hm : m ≤ k.val) :
    coordinateVertex z (Function.update a k t) m = coordinateVertex z a m := by
  unfold coordinateVertex
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i.val < m
  · have hn : i ≠ k := by intro he; subst i; omega
    simp only [if_pos h,Function.update_of_ne hn]
  · simp only [if_neg h]

theorem actual_stage_projected_path (a : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) :
    affineNativeMap z (nativePrefixLinear (k.val+1))
      (nativeClockHomeomorph z (Function.update a k t)) =
      coordinatePath (coordinateVertex z a k.val) k t := by
  rw [nativePrefixMap_vertex,← coordinateVertex_step z (Function.update a k t) k,
    coordinateVertex_update_before z a k t k.val (le_refl _),Function.update_self]

def actualStageDefect (Q : ActualModelEnd) (a : Fin 4 → ℝ) (k : Fin 4)
    (v : Model 4) (t : ℝ) : ActualModelEnd :=
  covariantDerivative (actualPrefixCoefficients S hS p z (k.val+1))
    (nativePrefixFrame S hS p z Q (k.val+1)) v
    (nativeClockHomeomorph z (Function.update a k t))

/-- Four literal scalar-time defect ODEs with SAME original native coefficient
and actual curvature forcing. No flatness or initial-zero input is used. -/
theorem actual_all_stage_path_ODE
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (a : Fin 4 → ℝ) (k : Fin 4) (v : Model 4) (t : ℝ)
    (hy : nativeClockHomeomorph z (Function.update a k t) ∈
      fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) :
    HasDerivAt (actualStageDefect S hS p z Q a k v)
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp
        (actualStageDefect S hS p z Q a k v t) -
        (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p)
          (coordinatePath (coordinateVertex z a k.val) k t)
          (nativePrefixLinear (k.val+1) v)
          (EuclideanSpace.basisFun (Fin 4) ℝ k)).comp
          (nativePrefixFrame S hS p z Q (k.val+1)
            (nativeClockHomeomorph z (Function.update a k t)))) t := by
  let D := GG14Data.ofActual S hS p z hz
  let B := actualPrefixCoefficients S hS p z (k.val+1)
  let F := nativePrefixFrame S hS p z Q (k.val+1)
  let y := nativeClockHomeomorph z (Function.update a k t)
  have hR := covariantDerivative_smoothOn B F D.native_open
    (actualPrefixCoefficients_smooth S hS p z hz (k.val+1))
    (actual_nativePrefixFrame_smooth S hS p z hz Q (k.val+1)) v
  have hd := ((hR.contDiffAt (D.native_open.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hc := hd.comp_hasDerivAt t (nativeClockLine_hasDerivAt z a k t)
  have he := actual_all_stage_defect_directional S hS p z hz Q k y hy v
  change fderiv ℝ (covariantDerivative B F v) y
      (EuclideanSpace.basisFun (Fin 4) ℝ k) = _ at he
  rw [he] at hc
  change HasDerivAt (fun τ => actualStageDefect S hS p z Q a k v τ) _ t
  simpa only [Function.comp_def,B,F,y,actualStageDefect,actualPrefixCoefficients,
    affinePullbackCoefficients,ContinuousLinearMap.comp_apply,nativePrefixLinear_basis,
    show k.val < k.val+1 by omega,if_true,actual_stage_projected_path,
    coordinateCoefficient,ContinuousLinearMap.neg_comp] using hc

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_all_stage_path_ODE
