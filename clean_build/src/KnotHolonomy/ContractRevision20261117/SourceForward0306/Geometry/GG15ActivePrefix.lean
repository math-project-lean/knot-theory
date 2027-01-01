import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15PrefixSlots
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15PrefixDefect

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
local instance activePrefixEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance activePrefixEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem nativeClockLine_readback (a : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) :
    nativeClockHomeomorph z (Function.update a k t) =
      coordinatePath (nativeClockHomeomorph z a) k (t-a k) := by
  apply nativeClockCLE.injective
  change nativeClockCLE (z + nativeClockCLE.symm (Function.update a k t)) =
    nativeClockCLE ((z + nativeClockCLE.symm a) +
      (t-a k) • EuclideanSpace.basisFun (Fin 4) ℝ k)
  simp only [map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,nativeClock_basis_entry]
  by_cases hi : i = k
  · subst i; simp
  · simp [Function.update_of_ne hi,Ne.symm hi]

theorem nativeClockLine_hasDerivAt (a : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) :
    HasDerivAt (fun τ => nativeClockHomeomorph z (Function.update a k τ))
      (EuclideanSpace.basisFun (Fin 4) ℝ k) t := by
  have he : (fun τ => nativeClockHomeomorph z (Function.update a k τ)) =
      (fun τ => coordinatePath (nativeClockHomeomorph z a) k (τ-a k)) :=
    funext (fun τ => nativeClockLine_readback z a k τ)
  rw [he]
  have h := (coordinatePath_hasDerivAt (nativeClockHomeomorph z a) k (t-a k)).scomp t
    ((hasDerivAt_id t).sub_const (a k))
  simpa only [Function.comp_def,one_smul,id_eq] using h

/-- Every ACTUAL intermediate frame is parallel in its CURRENT coordinate
for the exact affine pullback of the original connection. No Cartan0 assumed. -/
theorem actual_prefix_current_covariant_zero
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (k : Fin 4)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) :
    covariantDerivative (actualPrefixCoefficients S hS p z (k.val+1))
      (nativePrefixFrame S hS p z Q (k.val+1))
      (EuclideanSpace.basisFun (Fin 4) ℝ k) x = 0 := by
  let D := GG14Data.ofActual S hS p z hz
  let a := (nativeClockHomeomorph z).symm x
  have ha : a ∈ fixedClockBox D.clockRadius := fixedNativeBox_inverse_mem hx
  have hn : ‖a‖ < D.clockRadius := by simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  have habs : |a k| < D.clockRadius :=
    lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a k) hn
  have ht : a k ∈ Ioo (-2*D.clockRadius) (2*D.clockRadius) := by
    have hp := D.clockRadius_pos
    have hab := abs_lt.mp habs
    constructor <;> linarith
  have hax : nativeClockHomeomorph z a = x := (nativeClockHomeomorph z).apply_symm_apply x
  have hpoint : nativeClockHomeomorph z (Function.update a k (a k)) = x := by
    simpa only [Function.update_eq_self] using hax
  have hF := actual_nativePrefixFrame_smooth S hS p z hz Q (k.val+1)
  have hd := ((hF.contDiffAt (D.native_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hdp : HasFDerivAt (nativePrefixFrame S hS p z Q (k.val+1))
      (fderiv ℝ (nativePrefixFrame S hS p z Q (k.val+1)) x)
      (nativeClockHomeomorph z (Function.update a k (a k))) := by rw [hpoint]; exact hd
  have hc := hdp.comp_hasDerivAt (a k) (nativeClockLine_hasDerivAt z a k (a k))
  have ho := actual_prefix_coordinate_ODE S hS p z hz Q a ha k (a k) ht
  have hc' : HasDerivAt
      (fun τ => prefixFrame S hS p z Q (k.val+1) (Function.update a k τ))
      (fderiv ℝ (nativePrefixFrame S hS p z Q (k.val+1)) x
        (EuclideanSpace.basisFun (Fin 4) ℝ k)) (a k) := by
    simpa only [Function.comp_def,nativePrefixFrame,Homeomorph.symm_apply_apply] using hc
  have he := hc'.unique ho
  have hval : prefixFrame S hS p z Q (k.val+1) (Function.update a k (a k)) =
      nativePrefixFrame S hS p z Q (k.val+1) x := by
    simp only [Function.update_eq_self,nativePrefixFrame,a]
  rw [hval] at he
  have hproj : affineNativeMap z (nativePrefixLinear (k.val+1)) x =
      coordinateVertex z a (k.val+1) := by
    rw [← hax]
    exact nativePrefixMap_vertex z a (k.val+1)
  unfold covariantDerivative
  rw [he]
  simp only [actualPrefixCoefficients,affinePullbackCoefficients,ContinuousLinearMap.comp_apply,
    nativePrefixLinear_basis,show k.val < k.val+1 by omega,if_true,hproj,
    coordinateCoefficient,coordinateVertex_step,ContinuousLinearMap.neg_comp,neg_add_cancel]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.nativeClockLine_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_prefix_current_covariant_zero
