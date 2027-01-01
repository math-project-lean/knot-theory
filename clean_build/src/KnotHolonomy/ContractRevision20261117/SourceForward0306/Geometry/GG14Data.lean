import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14NativeLaws
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14StageLaws

/- Entire GG14 local transport contract. The constructor takes only the
original S,hS and a point of its actual native chart. All bounds, radius,
solutions, joint smoothness and backwards inverses are produced internally.
This is NOT the GG15 all-direction-flat-frame theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG14
open Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance dataEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance dataEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

structure GG14Data (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4) where
  clockRadius : ℝ
  clockRadius_pos : 0 < clockRadius
  native_open : IsOpen (fixedNativeBox z clockRadius)
  native_center : z ∈ fixedNativeBox z clockRadius
  native_simplyConnected : SimplyConnectedSpace (fixedNativeBox z clockRadius)
  native_source : fixedNativeBox z clockRadius ⊆
    ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart
  native_smooth : ContDiffOn ℝ ∞ (nativeFourCoordinateFrame S hS p z)
    (fixedNativeBox z clockRadius ×ˢ (Set.univ : Set ActualModelEnd))
  clock_smooth : ContDiffOn ℝ ∞ (fourCoordinateFrame S hS p z)
    (fixedClockBox clockRadius ×ˢ (Set.univ : Set ActualModelEnd))
  initial_value : ∀ Q : ActualModelEnd, nativeFourCoordinateFrame S hS p z (z,Q) = Q
  native_bijective : ∀ x ∈ fixedNativeBox z clockRadius,
    ∀ Q : AdjointModel ≃L[ℝ] AdjointModel,
      Function.Bijective (nativeFourCoordinateFrame S hS p z (x,Q.toContinuousLinearMap))
  native_backwards : ∀ x ∈ fixedNativeBox z clockRadius,
    ∀ Q : AdjointModel ≃L[ℝ] AdjointModel,
      (nativeBackwardFourCoordinateFrame S hS p z x Q).comp
        (nativeFourCoordinateFrame S hS p z (x,Q.toContinuousLinearMap)) = ContinuousLinearMap.id ℝ AdjointModel ∧
      (nativeFourCoordinateFrame S hS p z (x,Q.toContinuousLinearMap)).comp
        (nativeBackwardFourCoordinateFrame S hS p z x Q) = ContinuousLinearMap.id ℝ AdjointModel
  traversal : ∀ (a : Fin 4 → ℝ) (k : Fin 4),
    coordinatePath (coordinateVertex z a k.val) k (a k) = coordinateVertex z a (k.val+1)
  stage_source : ∀ a ∈ fixedClockBox clockRadius, ∀ (k : Fin 4) (t : ℝ),
    t ∈ Icc (-2*clockRadius) (2*clockRadius) →
    coordinatePath (coordinateVertex z a k.val) k t ∈
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart
  stage_ODE : ∀ a ∈ fixedClockBox clockRadius, ∀ (k : Fin 4) (Q : ActualModelEnd) (t : ℝ),
    t ∈ Ioo (-2*clockRadius) (2*clockRadius) →
    HasDerivAt (fun v => endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,v),Q))
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp
        (endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,t),Q))) t
  stage_backwards : ∀ a ∈ fixedClockBox clockRadius, ∀ k : Fin 4,
    (coordinateReverseFactor S hS p z a k).comp (coordinateStepFactor S hS p z a k) =
      ContinuousLinearMap.id ℝ AdjointModel ∧
    (coordinateStepFactor S hS p z a k).comp (coordinateReverseFactor S hS p z a k) =
      ContinuousLinearMap.id ℝ AdjointModel
  stage_unique : ∀ a ∈ fixedClockBox clockRadius, ∀ (k : Fin 4) (Q : ActualModelEnd) (F : ℝ → ActualModelEnd),
    ContinuousOn F (Icc (-clockRadius) clockRadius) →
    (∀ t ∈ Ioo (-clockRadius) clockRadius, HasDerivAt F
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp (F t)) t) →
    F 0 = Q →
    EqOn F (fun v => endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,v),Q))
      (Icc (-clockRadius) clockRadius)

/-- Actual producer, not a record filled by assumed smooth-solution fields. -/
def GG14Data.ofActual (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) :
    GG14Data S hS p z := by
  have h0 := actual_uniform_clock_data S hS p z hz
  let r : ℝ := Classical.choose h0
  have h1 := Classical.choose_spec h0
  let M : NNReal := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let δ : ℝ := Classical.choose h2
  have h3 := Classical.choose_spec h2
  obtain ⟨hr,hδ,hgeo,hPic,hVol,hK⟩ := h3
  refine {
    clockRadius := δ
    clockRadius_pos := hδ
    native_open := fixedNativeBox_isOpen z δ
    native_center := fixedNativeBox_center z hδ
    native_simplyConnected := fixedNativeBox_simplyConnected z hδ
    native_source := uniformNativeBox_source S hS p z M hr hδ hgeo hK
    native_smooth := uniformNativeFourCoordinateFrame_smoothOn S hS p z M hr hδ hgeo hPic hVol hK
    clock_smooth := uniformFourCoordinateFrame_smoothOn S hS p z M hr hδ hgeo hPic hVol hK
    initial_value := nativeFourCoordinateFrame_zero S hS p z
    native_bijective := ?_
    native_backwards := ?_
    traversal := coordinateVertex_step z
    stage_source := ?_
    stage_ODE := ?_
    stage_backwards := ?_
    stage_unique := ?_ }
  · intro x hx Q
    exact uniformFourCoordinateFrame_bijective S hS p z M hr hδ hgeo hPic hVol hK
      (fixedNativeBox_inverse_mem hx) Q
  · intro x hx Q
    exact uniformNativeBackwardFour_inverse S hS p z M hr hδ hgeo hPic hVol hK hx Q
  · intro a ha k t ht
    exact uniformCanonicalStage_source S hS p z M hr hδ hgeo hPic hVol hK ha k t ht
  · intro a ha k Q t ht
    exact uniformCanonicalStage_ODE S hS p z M hr hδ hgeo hPic hVol hK ha k Q t ht
  · intro a ha k
    exact uniformCoordinateStage_inverse S hS p z M hr hδ hgeo hPic hVol hK ha k
  · intro a ha k Q F hFc hF hF0
    exact uniformCanonicalStage_unique S hS p z M hr hδ hgeo hPic hVol hK ha k Q F hFc hF hF0

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG14Data.ofActual
