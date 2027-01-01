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
local instance LastDirectionEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance LastDirectionEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


/-- Alter only the last coordinate. No earlier transport segment changes. -/
theorem coordinateVertex_update_last (a : Fin 4 → ℝ) (t : ℝ)
    (m : ℕ) (hm : m ≤ 3) :
    coordinateVertex z (Function.update a 3 t) m = coordinateVertex z a m := by
  unfold coordinateVertex
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i.val < m
  · have hn : i ≠ (3 : Fin 4) := by intro he; subst i; norm_num at h; omega
    simp only [if_pos h,Function.update_of_ne hn]
  · simp only [if_neg h]

theorem fourCoordinateFrame_last_line (Q : ActualModelEnd) (a : Fin 4 → ℝ) (t : ℝ) :
    fourCoordinateFrame S hS p z (Function.update a 3 t,Q) =
      stageCurve S hS p z Q a 3 t := by
  simp only [fourCoordinateFrame,coordinateStepFactor,stageCurve,stageInitial,
    endpointWithInitialFrame]
  simp only [show (3 : Fin 4).val = 3 from rfl, show (2 : Fin 4).val = 2 from rfl,
    show (1 : Fin 4).val = 1 from rfl, show (0 : Fin 4).val = 0 from rfl]
  rw [coordinateVertex_update_last z a t 3 (by omega),
    coordinateVertex_update_last z a t 2 (by omega),
    coordinateVertex_update_last z a t 1 (by omega),
    coordinateVertex_update_last z a t 0 (by omega)]
  simp

/-- The produced native sequential frame is genuinely parallel in its final
coordinate. Other coordinates still require the actual curvature-defect proof. -/
theorem actual_last_direction_ODE (D : GG14Data S hS p z)
    (Q : ActualModelEnd) (a : Fin 4 → ℝ) (ha : a ∈ fixedClockBox D.clockRadius)
    (t : ℝ) (ht : t ∈ Ioo (-2*D.clockRadius) (2*D.clockRadius)) :
    HasDerivAt (fun v => fourCoordinateFrame S hS p z (Function.update a 3 v,Q))
      ((coordinateCoefficient S hS p 3 (coordinateVertex z a 3,t)).comp
        (fourCoordinateFrame S hS p z (Function.update a 3 t,Q))) t := by
  simp only [fourCoordinateFrame_last_line]
  exact D.stage_ODE a ha 3 (stageInitial S hS p z Q a 3) t ht

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.fourCoordinateFrame_last_line
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_last_direction_ODE
