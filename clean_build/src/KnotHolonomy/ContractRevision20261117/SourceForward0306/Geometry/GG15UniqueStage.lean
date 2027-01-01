import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15AllStagePath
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
local instance uniqueStageEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance uniqueStageEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem clockUpdate_mem_of_bound {r δ : ℝ} (hr : 0 ≤ r) (hrδ : r < δ)
    (a : Fin 4 → ℝ) (ha : ‖a‖ ≤ r) (k : Fin 4) (t : ℝ) (ht : |t| ≤ r) :
    Function.update a k t ∈ fixedClockBox δ := by
  have hb : ‖Function.update a k t‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    by_cases hi : i = k
    · subst i; simpa only [Function.update_self,Real.norm_eq_abs] using ht
    · rw [Function.update_of_ne hi]
      exact (norm_le_pi_norm a i).trans ha
  simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using lt_of_le_of_lt hb hrδ

/- Uniqueness of a comparison parallel frame does NOT require a Cartan0
hypothesis: it is forced to agree with the actual sequential ODE producer. -/
set_option maxHeartbeats 400000 in
theorem comparison_parallel_frame_stage
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (δ : ℝ) (hδ : 0 < δ)
    (hδD : δ ≤ (GG14Data.ofActual S hS p z hz).clockRadius)
    (G : Model 4 → ActualModelEnd)
    (hG : ContDiffOn ℝ ∞ G (fixedNativeBox z δ))
    (hparallel : ∀ x ∈ fixedNativeBox z δ, ∀ v : Model 4,
      covariantDerivative (actualReferenceCoverCoefficients S hS p) G v x = 0)
    (a : Fin 4 → ℝ) (ha : a ∈ fixedClockBox δ) (k : Fin 4) :
    G (coordinateVertex z a (k.val+1)) =
      (coordinateStepFactor S hS p z a k).comp (G (coordinateVertex z a k.val)) := by
  let D := GG14Data.ofActual S hS p z hz
  let r := (‖a‖+δ)/2
  have hn : ‖a‖ < δ := by simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg a]
  have har : ‖a‖ < r := by dsimp [r]; linarith
  have hrδ : r < δ := by dsimp [r]; linarith
  have haD : a ∈ fixedClockBox D.clockRadius := fixedClockBox_mono hδD ha
  have hpath (t : ℝ) (ht : t ∈ Icc (-r) r) :
      coordinatePath (coordinateVertex z a k.val) k t ∈ fixedNativeBox z δ := by
    have hclock := clockUpdate_mem_of_bound hr.le hrδ a har.le k t (abs_le.mpr ht)
    have hx : nativeClockHomeomorph z (Function.update a k t) ∈ fixedNativeBox z δ :=
      ⟨_,hclock,rfl⟩
    have hp := nativePrefixMap_mem z hx (k.val+1)
    rw [actual_stage_projected_path] at hp
    exact hp
  let F := fun t => G (coordinatePath (coordinateVertex z a k.val) k t)
  let H := fun t => endpointWithInitialFrame S hS p k
    ((coordinateVertex z a k.val,t),G (coordinateVertex z a k.val))
  have hF (t : ℝ) (ht : t ∈ Icc (-r) r) : HasDerivAt F
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp (F t)) t := by
    let y := coordinatePath (coordinateVertex z a k.val) k t
    have hd := ((hG.contDiffAt ((fixedNativeBox_isOpen z δ).mem_nhds (hpath t ht))).differentiableAt
      (by simp)).hasFDerivAt
    have hc := hd.comp_hasDerivAt t (coordinatePath_hasDerivAt (coordinateVertex z a k.val) k t)
    have hp := hparallel y (hpath t ht) (EuclideanSpace.basisFun (Fin 4) ℝ k)
    change fderiv ℝ G y (EuclideanSpace.basisFun (Fin 4) ℝ k) +
      (actualReferenceCoverCoefficients S hS p y (EuclideanSpace.basisFun (Fin 4) ℝ k)).comp (G y) = 0 at hp
    have he := eq_neg_iff_add_eq_zero.mpr hp
    rw [he] at hc
    simpa only [F,y,Function.comp_def,coordinateCoefficient,ContinuousLinearMap.neg_comp] using hc
  have hH (t : ℝ) (ht : t ∈ Icc (-r) r) : HasDerivAt H
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp (H t)) t :=
    D.stage_ODE a haD k (G (coordinateVertex z a k.val)) t
      ⟨by linarith [ht.1,D.clockRadius_pos],by linarith [ht.2,D.clockRadius_pos]⟩
  have hseg : ∀ t ∈ Icc (-r) r,
      (coordinateVertex z a k.val,t) ∈ coordinateParameterDomain S p k := by
    intro t ht
    exact D.native_source (fixedNativeBox_mono z hδD (hpath t ht))
  have hinit : F 0 = H 0 := by
    simp only [F,H,coordinatePath,zero_smul,add_zero,endpointWithInitialFrame_zero]
  have he := coordinateTransport_unique S hS p k (coordinateVertex z a k.val)
    hseg (show (0 : ℝ) ∈ Ioo (-r) r by constructor <;> linarith)
    F H (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hH t ht).continuousAt.continuousWithinAt)
    (fun t ht => hF t (Ioo_subset_Icc_self ht))
    (fun t ht => hH t (Ioo_subset_Icc_self ht)) hinit
  have hab0 : |a k| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a k
  have hend := he (abs_le.mp (hab0.trans har.le))
  simpa only [F,H,coordinateVertex_step,endpointWithInitialFrame,coordinateStepFactor] using hend

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.comparison_parallel_frame_stage
