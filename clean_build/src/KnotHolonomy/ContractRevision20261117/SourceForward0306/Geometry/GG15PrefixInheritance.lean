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
local instance inheritEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance inheritEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem prefixClock_succ_of_zero (a : Fin 4 → ℝ) (k : Fin 4) (hk : a k = 0) :
    prefixClock a (k.val+1) = prefixClock a k.val := by
  funext i
  by_cases hi : i.val < k.val
  · simp only [prefixClock_apply,if_pos hi,if_pos (show i.val < k.val+1 by omega)]
  · by_cases hik : i = k
    · subst i; simp [prefixClock,hk]
    · have hv : i.val ≠ k.val := fun h => hik (Fin.ext h)
      have hi' : ¬ i.val < k.val+1 := by omega
      simp only [prefixClock_apply,if_neg hi,if_neg hi']

theorem nativePrefixFrame_inherits (Q : ActualModelEnd) (k : Fin 4) (x : Model 4)
    (hk : (nativeClockHomeomorph z).symm x k = 0) :
    nativePrefixFrame S hS p z Q (k.val+1) x =
      nativePrefixFrame S hS p z Q k.val x := by
  unfold nativePrefixFrame prefixFrame
  rw [prefixClock_succ_of_zero _ k hk]

theorem actual_prefix_tangent_derivative_inherits
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (k i : Fin 4) (hi : i.val < k.val)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (hk : (nativeClockHomeomorph z).symm x k = 0) :
    fderiv ℝ (nativePrefixFrame S hS p z Q (k.val+1)) x
      (EuclideanSpace.basisFun (Fin 4) ℝ i) =
    fderiv ℝ (nativePrefixFrame S hS p z Q k.val) x
      (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let D := GG14Data.ofActual S hS p z hz
  let a := (nativeClockHomeomorph z).symm x
  have hki : k ≠ i := by intro he; subst i; omega
  have hax : nativeClockHomeomorph z (Function.update a i (a i)) = x := by
    simpa only [Function.update_eq_self] using (nativeClockHomeomorph z).apply_symm_apply x
  have hcurve : (fun t => nativePrefixFrame S hS p z Q (k.val+1)
      (nativeClockHomeomorph z (Function.update a i t))) =
      (fun t => nativePrefixFrame S hS p z Q k.val
      (nativeClockHomeomorph z (Function.update a i t))) := by
    funext t
    have hkt : Function.update a i t k = 0 := by
      rw [Function.update_of_ne hki]
      exact hk
    simp only [nativePrefixFrame,prefixFrame,Homeomorph.symm_apply_apply,
      prefixClock_succ_of_zero _ k hkt]
  have hm := actual_nativePrefixFrame_smooth S hS p z hz Q (k.val+1)
  have hn := actual_nativePrefixFrame_smooth S hS p z hz Q k.val
  have hmd := ((hm.contDiffAt (D.native_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hnd := ((hn.contDiffAt (D.native_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hmp : HasFDerivAt (nativePrefixFrame S hS p z Q (k.val+1))
      (fderiv ℝ (nativePrefixFrame S hS p z Q (k.val+1)) x)
      (nativeClockHomeomorph z (Function.update a i (a i))) := by rw [hax]; exact hmd
  have hnp : HasFDerivAt (nativePrefixFrame S hS p z Q k.val)
      (fderiv ℝ (nativePrefixFrame S hS p z Q k.val) x)
      (nativeClockHomeomorph z (Function.update a i (a i))) := by rw [hax]; exact hnd
  have hmc := hmp.comp_hasDerivAt (a i) (nativeClockLine_hasDerivAt z a i (a i))
  have hnc := hnp.comp_hasDerivAt (a i) (nativeClockLine_hasDerivAt z a i (a i))
  simp only [Function.comp_def] at hmc hnc
  rw [hcurve] at hmc
  exact hmc.unique hnc

/-- Initial transverse defects pass to the previous ACTUAL production stage.
This is an equality, not an assumed zero initial defect. -/
theorem actual_prefix_defect_inherits
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (k i : Fin 4) (hi : i.val < k.val)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (hk : (nativeClockHomeomorph z).symm x k = 0) :
    covariantDerivative (actualPrefixCoefficients S hS p z (k.val+1))
      (nativePrefixFrame S hS p z Q (k.val+1)) (EuclideanSpace.basisFun (Fin 4) ℝ i) x =
    covariantDerivative (actualPrefixCoefficients S hS p z k.val)
      (nativePrefixFrame S hS p z Q k.val) (EuclideanSpace.basisFun (Fin 4) ℝ i) x := by
  have hproj : affineNativeMap z (nativePrefixLinear (k.val+1)) x =
      affineNativeMap z (nativePrefixLinear k.val) x := by
    rw [nativePrefixMap_readback,nativePrefixMap_readback,prefixClock_succ_of_zero _ k hk]
  have hB : actualPrefixCoefficients S hS p z (k.val+1) x
      (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      actualPrefixCoefficients S hS p z k.val x (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    simp only [actualPrefixCoefficients,affinePullbackCoefficients,ContinuousLinearMap.comp_apply,
      nativePrefixLinear_basis,show i.val < k.val+1 by omega,hi,if_true,hproj]
  unfold covariantDerivative
  rw [actual_prefix_tangent_derivative_inherits S hS p z hz Q k i hi x hx hk,
    nativePrefixFrame_inherits S hS p z Q k x hk,hB]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_prefix_tangent_derivative_inherits
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_prefix_defect_inherits
