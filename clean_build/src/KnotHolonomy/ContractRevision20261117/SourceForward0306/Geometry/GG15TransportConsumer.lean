import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14Data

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
local instance consumerEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance consumerEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)

def stageInitial (Q : ActualModelEnd) (a : Fin 4 → ℝ) (k : Fin 4) : ActualModelEnd :=
  match k.val with
  | 0 => Q
  | 1 => (coordinateStepFactor S hS p z a 0).comp Q
  | 2 => (coordinateStepFactor S hS p z a 1).comp ((coordinateStepFactor S hS p z a 0).comp Q)
  | _ => (coordinateStepFactor S hS p z a 2).comp
      ((coordinateStepFactor S hS p z a 1).comp ((coordinateStepFactor S hS p z a 0).comp Q))

def stageCurve (Q : ActualModelEnd) (a : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) : ActualModelEnd :=
  endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,t),stageInitial S hS p z Q a k)

structure TransportCandidate (D : GG14Data S hS p z) (Q : AdjointModel ≃L[ℝ] AdjointModel) : Prop where
  native_smooth : ContDiffOn ℝ ∞ (fun x => nativeFourCoordinateFrame S hS p z (x,Q.toContinuousLinearMap))
    (fixedNativeBox z D.clockRadius)
  basepoint : nativeFourCoordinateFrame S hS p z (z,Q.toContinuousLinearMap) = Q.toContinuousLinearMap
  backwards : ∀ x ∈ fixedNativeBox z D.clockRadius,
    (nativeBackwardFourCoordinateFrame S hS p z x Q).comp
      (nativeFourCoordinateFrame S hS p z (x,Q.toContinuousLinearMap)) = ContinuousLinearMap.id ℝ AdjointModel ∧
    (nativeFourCoordinateFrame S hS p z (x,Q.toContinuousLinearMap)).comp
      (nativeBackwardFourCoordinateFrame S hS p z x Q) = ContinuousLinearMap.id ℝ AdjointModel
  stage_basepoint : ∀ (a : Fin 4 → ℝ) (k : Fin 4),
    stageCurve S hS p z Q.toContinuousLinearMap a k 0 = stageInitial S hS p z Q.toContinuousLinearMap a k
  stage_next : ∀ (a : Fin 4 → ℝ) (j : Fin 3),
    stageInitial S hS p z Q.toContinuousLinearMap a j.succ =
      stageCurve S hS p z Q.toContinuousLinearMap a j.castSucc (a j.castSucc)
  terminal : ∀ a : Fin 4 → ℝ,
    nativeFourCoordinateFrame S hS p z (nativeClockHomeomorph z a,Q.toContinuousLinearMap) =
      stageCurve S hS p z Q.toContinuousLinearMap a 3 (a 3)
  stage_ODE : ∀ a ∈ fixedClockBox D.clockRadius, ∀ (k : Fin 4) (t : ℝ),
    t ∈ Ioo (-2*D.clockRadius) (2*D.clockRadius) →
    HasDerivAt (stageCurve S hS p z Q.toContinuousLinearMap a k)
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp
        (stageCurve S hS p z Q.toContinuousLinearMap a k t)) t

theorem consumeActualTransport (D : GG14Data S hS p z) (Q : AdjointModel ≃L[ℝ] AdjointModel) :
    TransportCandidate S hS p z D Q := by
  refine {
    native_smooth := ?_
    basepoint := D.initial_value Q.toContinuousLinearMap
    backwards := fun x hx => D.native_backwards x hx Q
    stage_basepoint := ?_
    stage_next := ?_
    terminal := ?_
    stage_ODE := ?_ }
  · exact D.native_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hx,Set.mem_univ _⟩)
  · intro a k
    exact endpointWithInitialFrame_zero S hS p k (coordinateVertex z a k.val)
      (stageInitial S hS p z Q.toContinuousLinearMap a k)
  · intro a j
    fin_cases j <;> rfl
  · intro a
    simp only [nativeFourCoordinateFrame,Homeomorph.symm_apply_apply]
    rfl
  · intro a ha k t ht
    have hd := D.stage_ODE a ha k (stageInitial S hS p z Q.toContinuousLinearMap a k) t ht
    exact hd

/-- Same original S,hS and actual source point, not a hypothetical GG14 record. -/
theorem actualCandidate (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : AdjointModel ≃L[ℝ] AdjointModel) :
    TransportCandidate S hS p z (GG14Data.ofActual S hS p z hz) Q :=
  consumeActualTransport S hS p z (GG14Data.ofActual S hS p z hz) Q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.consumeActualTransport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actualCandidate
