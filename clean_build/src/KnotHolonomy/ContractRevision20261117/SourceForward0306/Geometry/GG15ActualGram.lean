import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15TransportConsumer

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
local instance actualGramEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualGramEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


/-- Original connection skewness preserves the actual initial Hilbert Gram
on every constructed stage, independently of the missing physical Cartan0. -/
theorem actual_coordinateStepFactor_inner
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (a : Fin 4 → ℝ)
    (ha : a ∈ fixedClockBox (GG14Data.ofActual S hS p z hz).clockRadius)
    (k : Fin 4) (u v : AdjointModel) :
    inner ℝ (coordinateStepFactor S hS p z a k u) (coordinateStepFactor S hS p z a k v) =
      inner ℝ u v := by
  let D := GG14Data.ofActual S hS p z hz
  let F : ℝ → ActualModelEnd := fun t => endpointWithInitialFrame S hS p k
    ((coordinateVertex z a k.val,t),ContinuousLinearMap.id ℝ AdjointModel)
  have hd (t : ℝ) (ht : t ∈ Icc (-D.clockRadius) D.clockRadius) :
      HasDerivAt F ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp (F t)) t :=
    D.stage_ODE a ha k (ContinuousLinearMap.id ℝ AdjointModel) t
      ⟨by linarith [ht.1,D.clockRadius_pos],by linarith [ht.2,D.clockRadius_pos]⟩
  have hc : ContinuousOn F (Icc (-D.clockRadius) D.clockRadius) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hseg : ∀ t ∈ Icc (-D.clockRadius) D.clockRadius,
      (coordinateVertex z a k.val,t) ∈ coordinateParameterDomain S p k := by
    intro t ht
    exact D.stage_source a ha k t ⟨by linarith [ht.1,D.clockRadius_pos],
      by linarith [ht.2,D.clockRadius_pos]⟩
  have hn : ‖a‖ < D.clockRadius := by simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  have hab0 : |a k| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a k
  have ht := abs_le.mp (hab0.trans hn.le)
  have h := coordinateTransport_inner_preserved S hS p k (coordinateVertex z a k.val)
    hseg (show (0 : ℝ) ∈ Ioo (-D.clockRadius) D.clockRadius by
      constructor <;> linarith [D.clockRadius_pos]) F hc
      (fun t ht => hd t (Ioo_subset_Icc_self ht)) u v (a k) ht
  simpa only [F,endpointWithInitialFrame,ContinuousLinearMap.comp_id,
    scaledEndpoint_zero,ContinuousLinearMap.id_apply,coordinateStepFactor] using h

theorem actual_native_frame_inner
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (x : Model 4)
    (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (u v : AdjointModel) :
    inner ℝ (nativeFourCoordinateFrame S hS p z (x,Q) u)
      (nativeFourCoordinateFrame S hS p z (x,Q) v) = inner ℝ (Q u) (Q v) := by
  let a := (nativeClockHomeomorph z).symm x
  have ha := fixedNativeBox_inverse_mem hx
  have h (k : Fin 4) (c d : AdjointModel) :=
    actual_coordinateStepFactor_inner S hS p z hz a ha k c d
  change inner ℝ (fourCoordinateFrame S hS p z (a,Q) u)
    (fourCoordinateFrame S hS p z (a,Q) v) = _
  simp only [fourCoordinateFrame,ContinuousLinearMap.comp_apply]
  rw [h 3,h 2,h 1,h 0]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_coordinateStepFactor_inner
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_native_frame_inner
