import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15ParallelReduction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15UniqueFrame

/- CONDITIONAL DATA ASSEMBLY ONLY. The exact original GG13 physical Cartan0
supplier is NOT instantiated here. No unconditional ofActual endpoint,
actual downstream consumer completion, or fixed-unit completion is claimed. -/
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
local instance conditionalGG15EndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance conditionalGG15EndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}


open Geometry.GG15Transport

structure GG15Data (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4) where
  clockRadius : ℝ
  clockRadius_pos : 0 < clockRadius
  native_open : IsOpen (fixedNativeBox z clockRadius)
  native_center : z ∈ fixedNativeBox z clockRadius
  native_simplyConnected : SimplyConnectedSpace (fixedNativeBox z clockRadius)
  native_strictTail : fixedNativeBox z clockRadius ⊆ actualStrictTail S p
  allInitial_smooth : ContDiffOn ℝ ∞ (nativeFourCoordinateFrame S hS p z)
    (fixedNativeBox z clockRadius ×ˢ (Set.univ : Set ActualModelEnd))
  initial_value : ∀ Q : ActualModelEnd, producedFrame S hS p z Q z = Q
  allDirections_parallel : ∀ Q : ActualModelEnd, ∀ x ∈ fixedNativeBox z clockRadius,
    ∀ v : Model 4, covariantDerivative (actualReferenceCoverCoefficients S hS p)
      (producedFrame S hS p z Q) v x = 0
  native_backwards : ∀ x ∈ fixedNativeBox z clockRadius,
    ∀ Q : AdjointModel ≃L[ℝ] AdjointModel,
      (nativeBackwardFourCoordinateFrame S hS p z x Q).comp
        (producedFrame S hS p z Q.toContinuousLinearMap x) = ContinuousLinearMap.id ℝ AdjointModel ∧
      (producedFrame S hS p z Q.toContinuousLinearMap x).comp
        (nativeBackwardFourCoordinateFrame S hS p z x Q) = ContinuousLinearMap.id ℝ AdjointModel
  normalized_parallel_unique : ∀ (Q : ActualModelEnd) (G : Model 4 → ActualModelEnd),
    ContDiffOn ℝ ∞ G (fixedNativeBox z clockRadius) →
    (∀ x ∈ fixedNativeBox z clockRadius, ∀ v : Model 4,
      covariantDerivative (actualReferenceCoverCoefficients S hS p) G v x = 0) →
    G z = Q → EqOn G (producedFrame S hS p z Q) (fixedNativeBox z clockRadius)

/-- Conditional on the EXACT original missing upstream theorem. This does
not add a SOURCE hypothesis: no unconditional actual constructor is claimed. -/
def GG15Data.fromProvedOriginalCartan
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4) (hz : z ∈ actualStrictTail S p)
    (hOriginalCartan : ∀ y ∈ actualStrictTail S p, ∀ v w : Model 4,
      actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) y v w = 0) :
    GG15Data S hS p z := by
  have hm := actualStrictTail_margin_box S hS p z hz
  let δ : ℝ := Classical.choose hm
  have hδall := Classical.choose_spec hm
  obtain ⟨hδ,hD,hbox⟩ := hδall
  let D := GG14Data.ofActual S hS p z hz.1
  have hδD : δ ≤ D.clockRadius := by dsimp [D]; linarith
  have hsub : fixedNativeBox z δ ⊆ fixedNativeBox z D.clockRadius :=
    fixedNativeBox_mono z hδD
  refine {
    clockRadius := δ
    clockRadius_pos := hδ
    native_open := fixedNativeBox_isOpen z δ
    native_center := fixedNativeBox_center z hδ
    native_simplyConnected := fixedNativeBox_simplyConnected z hδ
    native_strictTail := (fixedNativeBox_mono z (show δ ≤ 2*δ by linarith)).trans hbox
    allInitial_smooth := D.native_smooth.mono (fun xQ hxQ => ⟨hsub hxQ.1,hxQ.2⟩)
    initial_value := D.initial_value
    allDirections_parallel := ?_
    native_backwards := fun x hx Q => D.native_backwards x (hsub hx) Q
    normalized_parallel_unique := ?_ }
  · intro Q x hx v
    exact covariantDerivative_zero_of_basis _ _ x
      (fun i => actual_final_basis_parallel_of_strictTail_curvature S hS p z hz
        hOriginalCartan Q δ hδ hD hbox x hx i) v
  · intro Q G hG hGp hG0
    exact comparison_parallel_frame_eq_produced S hS p z hz.1 δ hδ hδD Q G hG hGp hG0

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG15Data.fromProvedOriginalCartan
