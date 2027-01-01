import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15AllStagePath
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15PrefixInheritance
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15MarginBox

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
local instance propagationEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance propagationEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


/- CONDITIONAL elimination of the exact still-unpublished GG13 Cartan result.
The hypothesis below is NOT an added SOURCE input and this file does NOT
construct an unconditional GG15 endpoint or confer completion credit. -/
set_option maxHeartbeats 400000 in
theorem actual_stage_zero_propagation_of_strictTail_curvature
    (hz : z ∈ actualStrictTail S p)
    (hflat : ∀ y ∈ actualStrictTail S p, ∀ v w : Model 4,
      actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) y v w = 0)
    (Q : ActualModelEnd) (δ : ℝ) (hδ : 0 < δ)
    (hD : 2*δ ≤ (GG14Data.ofActual S hS p z hz.1).clockRadius)
    (hbox : fixedNativeBox z (2*δ) ⊆ actualStrictTail S p)
    (a : Fin 4 → ℝ) (ha : a ∈ fixedClockBox δ)
    (k i : Fin 4) (hi : i.val < k.val)
    (hprev : ∀ x ∈ fixedNativeBox z δ,
      covariantDerivative (actualPrefixCoefficients S hS p z k.val)
        (nativePrefixFrame S hS p z Q k.val)
        (EuclideanSpace.basisFun (Fin 4) ℝ i) x = 0) :
    covariantDerivative (actualPrefixCoefficients S hS p z (k.val+1))
      (nativePrefixFrame S hS p z Q (k.val+1))
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (nativeClockHomeomorph z a) = 0 := by
  let D := GG14Data.ofActual S hS p z hz.1
  let F := actualStageDefect S hS p z Q a k (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hδD : δ ≤ D.clockRadius := by dsimp [D]; linarith
  have hy (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      nativeClockHomeomorph z (Function.update a k t) ∈ fixedNativeBox z (2*δ) :=
    ⟨_,clockUpdate_closed_mem_outer hδ ha k t (abs_le.mpr ht),rfl⟩
  have hyD (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      nativeClockHomeomorph z (Function.update a k t) ∈ fixedNativeBox z D.clockRadius :=
    fixedNativeBox_mono z hD (hy t ht)
  have hpath (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      coordinatePath (coordinateVertex z a k.val) k t ∈ actualStrictTail S p := by
    have hp := hbox (nativePrefixMap_mem z (hy t ht) (k.val+1))
    rw [actual_stage_projected_path] at hp
    exact hp
  have hODE (t : ℝ) (ht : t ∈ Icc (-δ) δ) : HasDerivAt F
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp (F t)) t := by
    have h := actual_all_stage_path_ODE S hS p z hz.1 Q a k
      (EuclideanSpace.basisFun (Fin 4) ℝ i) t (hyD t ht)
    have hC := hflat _ (hpath t ht) (nativePrefixLinear (k.val+1)
      (EuclideanSpace.basisFun (Fin 4) ℝ i)) (EuclideanSpace.basisFun (Fin 4) ℝ k)
    simpa only [hC,ContinuousLinearMap.zero_comp,sub_zero,F] using h
  have hFc : ContinuousOn F (Icc (-δ) δ) :=
    fun t ht => (hODE t ht).continuousAt.continuousWithinAt
  have hseg : ∀ t ∈ Icc (-δ) δ,
      (coordinateVertex z a k.val,t) ∈ coordinateParameterDomain S p k := by
    intro t ht
    exact (hpath t ht).1
  have hinit : F 0 = (0 : ActualModelEnd) := by
    let x0 := nativeClockHomeomorph z (Function.update a k 0)
    have hx0 : x0 ∈ fixedNativeBox z δ := ⟨_,clockUpdate_zero_mem ha k,rfl⟩
    have hx0D := fixedNativeBox_mono z hδD hx0
    have hk0 : (nativeClockHomeomorph z).symm x0 k = 0 := by
      simp only [x0,Homeomorph.symm_apply_apply,Function.update_self]
    change covariantDerivative (actualPrefixCoefficients S hS p z (k.val+1))
      (nativePrefixFrame S hS p z Q (k.val+1)) (EuclideanSpace.basisFun (Fin 4) ℝ i) x0 = 0
    rw [actual_prefix_defect_inherits S hS p z hz.1 Q k i hi x0 hx0D hk0]
    exact hprev x0 hx0
  have hzeroODE (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      HasDerivAt (fun _ : ℝ => (0 : ActualModelEnd))
        ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp (0 : ActualModelEnd)) t := by
    simpa only [ContinuousLinearMap.comp_zero] using hasDerivAt_const t (0 : ActualModelEnd)
  have he := coordinateTransport_unique S hS p k (coordinateVertex z a k.val)
    hseg (show (0 : ℝ) ∈ Ioo (-δ) δ by constructor <;> linarith)
    F (fun _ => 0) hFc continuousOn_const
    (fun t ht => hODE t (Ioo_subset_Icc_self ht)) hzeroODE hinit
  have hn : ‖a‖ < δ := by simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  have hab0 : |a k| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a k
  have hab : |a k| ≤ δ := hab0.trans hn.le
  have hend := he (abs_le.mp hab)
  simpa only [F,actualStageDefect,Function.update_eq_self] using hend

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_stage_zero_propagation_of_strictTail_curvature
