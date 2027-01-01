import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14BoxTransport

/- Actual original B binding of the fixed-interval smooth endpoint. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance backwardFourFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance backwardFourFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance backwardFourFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance backwardFourFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def coordinateReverseFactor (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) (a : Fin 4 → ℝ) (k : Fin 4) : ActualModelEnd :=
  scaledEndpoint S hS p k (coordinateVertex z a (k.val+1),-a k)

def backwardFourCoordinateFrame (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) (a : Fin 4 → ℝ) (Q : AdjointModel ≃L[ℝ] AdjointModel) : ActualModelEnd :=
  Q.symm.toContinuousLinearMap.comp
    ((coordinateReverseFactor S hS p z a 0).comp
      ((coordinateReverseFactor S hS p z a 1).comp
        ((coordinateReverseFactor S hS p z a 2).comp (coordinateReverseFactor S hS p z a 3))))

theorem uniformCoordinateStage_inverse (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    {a : Fin 4 → ℝ} (ha : a ∈ fixedClockBox δ) (k : Fin 4) :
    (coordinateReverseFactor S hS p z a k).comp (coordinateStepFactor S hS p z a k) =
      ContinuousLinearMap.id ℝ AdjointModel ∧
    (coordinateStepFactor S hS p z a k).comp (coordinateReverseFactor S hS p z a k) =
      ContinuousLinearMap.id ℝ AdjointModel := by
  have hb := coordinateVertex_dist_le z a k.val hδ.le (fun i => (fixedClockBox_abs_lt ha i).le)
  have h := uniformEndpoint_reverse S hS p z M hr hδ hgeo hPic hVol k (hK k).1 (hK k).2
    (coordinateVertex z a k.val) hb (a k) (fixedClockBox_abs_lt ha k).le
  simpa only [coordinateReverseFactor,coordinateStepFactor,coordinateVertex_step] using h

theorem uniformBackwardFour_inverse (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    {a : Fin 4 → ℝ} (ha : a ∈ fixedClockBox δ) (Q : AdjointModel ≃L[ℝ] AdjointModel) :
    (backwardFourCoordinateFrame S hS p z a Q).comp
      (fourCoordinateFrame S hS p z (a,Q.toContinuousLinearMap)) = ContinuousLinearMap.id ℝ AdjointModel ∧
    (fourCoordinateFrame S hS p z (a,Q.toContinuousLinearMap)).comp
      (backwardFourCoordinateFrame S hS p z a Q) = ContinuousLinearMap.id ℝ AdjointModel := by
  let E := coordinateStepFactor S hS p z a
  let R := coordinateReverseFactor S hS p z a
  have hR (k : Fin 4) (v : AdjointModel) : R k (E k v) = v := by
    have h := (uniformCoordinateStage_inverse S hS p z M hr hδ hgeo hPic hVol hK ha k).1
    exact congrArg (fun T : ActualModelEnd => T v) h
  have hE (k : Fin 4) (v : AdjointModel) : E k (R k v) = v := by
    have h := (uniformCoordinateStage_inverse S hS p z M hr hδ hgeo hPic hVol hK ha k).2
    exact congrArg (fun T : ActualModelEnd => T v) h
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change Q.symm (R 0 (R 1 (R 2 (R 3 (E 3 (E 2 (E 1 (E 0 (Q v))))))))) = v
    rw [hR 3,hR 2,hR 1,hR 0]
    exact Q.symm_apply_apply v
  · apply ContinuousLinearMap.ext
    intro v
    change E 3 (E 2 (E 1 (E 0 (Q (Q.symm (R 0 (R 1 (R 2 (R 3 v))))))))) = v
    rw [Q.apply_symm_apply,hE 0,hE 1,hE 2,hE 3]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformCoordinateStage_inverse
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformBackwardFour_inverse
