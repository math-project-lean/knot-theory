import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16ActualLieDerivation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16VectorODE
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
local instance gg16BracketTransportGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance gg16BracketTransportSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actualCoordinateCoefficient_derivation (p : Completion.Surface d)
    (k : Fin 4) (zt : Model 4 × ℝ) (hzt : zt ∈ coordinateParameterDomain S p k)
    (a b : AdjointModel) :
    coordinateCoefficient S hS p k zt (actualModelBracket a b) =
      actualModelBracket (coordinateCoefficient S hS p k zt a) b +
      actualModelBracket a (coordinateCoefficient S hS p k zt b) := by
  have h := actualReferenceCoverCoefficients_Lie_derivation S hS p
    (coordinatePath zt.1 k zt.2) hzt (EuclideanSpace.basisFun (Fin 4) ℝ k) a b
  change -(actualReferenceCoverCoefficients S hS p _ _ (actualModelBracket a b)) = _
  rw [h,neg_add]
  change -(actualBracketCLM _ b) - actualBracketCLM a _ =
    actualBracketCLM (-_) b + actualBracketCLM a (-_)
  rw [actualBracketCLM.map_neg,ContinuousLinearMap.neg_apply,(actualBracketCLM a).map_neg]
  rfl

theorem actual_coordinateStepFactor_bracket (p : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (a : Fin 4 → ℝ)
    (ha : a ∈ fixedClockBox (GG14Data.ofActual S hS p z hz).clockRadius)
    (k : Fin 4) (u v : AdjointModel) :
    coordinateStepFactor S hS p z a k (actualModelBracket u v) =
      actualModelBracket (coordinateStepFactor S hS p z a k u)
        (coordinateStepFactor S hS p z a k v) := by
  let D := GG14Data.ofActual S hS p z hz
  let F : ℝ → ActualModelEnd := fun t => endpointWithInitialFrame S hS p k
    ((coordinateVertex z a k.val,t),ContinuousLinearMap.id ℝ AdjointModel)
  have hd (w : AdjointModel) (t : ℝ) (ht : t ∈ Icc (-D.clockRadius) D.clockRadius) :
      HasDerivAt (fun s => F s w)
        (coordinateCoefficient S hS p k (coordinateVertex z a k.val,t) (F t w)) t :=
    actualStageVector_hasDerivAt S hS p z hz a ha k _ w t
      ⟨by linarith [ht.1,D.clockRadius_pos],by linarith [ht.2,D.clockRadius_pos]⟩
  have hseg : ∀ t ∈ Icc (-D.clockRadius) D.clockRadius,
      (coordinateVertex z a k.val,t) ∈ coordinateParameterDomain S p k := by
    intro t ht
    exact D.stage_source a ha k t ⟨by linarith [ht.1,D.clockRadius_pos],
      by linarith [ht.2,D.clockRadius_pos]⟩
  have hb (t : ℝ) (ht : t ∈ Icc (-D.clockRadius) D.clockRadius) :
      HasDerivAt (fun s => actualModelBracket (F s u) (F s v))
        (coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)
          (actualModelBracket (F t u) (F t v))) t := by
    have h := (actualBracketCLM.hasFDerivAt.comp_hasDerivAt t (hd u t ht)).clm_apply (hd v t ht)
    rw [actualCoordinateCoefficient_derivation S hS p k _ (hseg t ht)]
    simpa only [Function.comp_apply,actualBracketCLM_apply] using h
  have he := actualCoordinateVector_unique S hS p k (coordinateVertex z a k.val)
    hseg (show (0 : ℝ) ∈ Ioo (-D.clockRadius) D.clockRadius by
      constructor <;> linarith [D.clockRadius_pos])
    (fun t => F t (actualModelBracket u v))
    (fun t => actualModelBracket (F t u) (F t v))
    (fun t ht => (hd _ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hb t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd _ t (Ioo_subset_Icc_self ht))
    (fun t ht => hb t (Ioo_subset_Icc_self ht))
    (by simp only [F,endpointWithInitialFrame,ContinuousLinearMap.comp_id,
      scaledEndpoint_zero,ContinuousLinearMap.id_apply])
  have hn : ‖a‖ < D.clockRadius := by
    simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  have hab : |a k| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a k
  exact he (abs_le.mp (hab.trans hn.le))

theorem actual_native_frame_bracket (p : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (x : Model 4)
    (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (u v : AdjointModel) :
    actualLocalColourField S hS p z x (actualModelBracket u v) =
      actualModelBracket (actualLocalColourField S hS p z x u)
        (actualLocalColourField S hS p z x v) := by
  let a := (nativeClockHomeomorph z).symm x
  have ha := fixedNativeBox_inverse_mem hx
  have h (k : Fin 4) (c d : AdjointModel) :=
    actual_coordinateStepFactor_bracket S hS p z hz a ha k c d
  change fourCoordinateFrame S hS p z (a,ContinuousLinearMap.id ℝ AdjointModel)
    (actualModelBracket u v) = _
  simp only [actualLocalColourField,nativeFourCoordinateFrame,fourCoordinateFrame,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
  rw [h 0,h 1,h 2,h 3]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualCoordinateCoefficient_derivation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actual_coordinateStepFactor_bracket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actual_native_frame_bracket
