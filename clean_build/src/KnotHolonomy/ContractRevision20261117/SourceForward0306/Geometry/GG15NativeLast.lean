import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15LastDirection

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
local instance nativeLastEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance nativeLastEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem nativeClock_last_line (a : Fin 4 → ℝ) (t : ℝ) :
    nativeClockHomeomorph z (Function.update a 3 t) =
      coordinatePath (coordinateVertex z a 3) 3 t := by
  rw [← coordinateVertex_eq_nativeClockMap]
  have h := coordinateVertex_step z (Function.update a 3 t) (3 : Fin 4)
  simp only [show (3 : Fin 4).val = 3 from rfl, Function.update_self] at h
  rw [coordinateVertex_update_last z a t 3 (by omega)] at h
  exact h.symm

theorem nativeFrame_last_line (Q : ActualModelEnd) (a : Fin 4 → ℝ) (t : ℝ) :
    nativeFourCoordinateFrame S hS p z
      (coordinatePath (coordinateVertex z a 3) 3 t,Q) =
    fourCoordinateFrame S hS p z (Function.update a 3 t,Q) := by
  rw [← nativeClock_last_line z a t]
  simp only [nativeFourCoordinateFrame,Homeomorph.symm_apply_apply]

/-- Actual original native frame, actual original native coordinate path,
and the literal selected original coefficient. No flatness premise. -/
theorem actual_native_last_direction_ODE
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (a : Fin 4 → ℝ)
    (ha : a ∈ fixedClockBox (GG14Data.ofActual S hS p z hz).clockRadius)
    (t : ℝ) (ht : t ∈ Ioo (-2*(GG14Data.ofActual S hS p z hz).clockRadius)
      (2*(GG14Data.ofActual S hS p z hz).clockRadius)) :
    HasDerivAt (fun v => nativeFourCoordinateFrame S hS p z
        (coordinatePath (coordinateVertex z a 3) 3 v,Q))
      ((coordinateCoefficient S hS p 3 (coordinateVertex z a 3,t)).comp
        (nativeFourCoordinateFrame S hS p z
          (coordinatePath (coordinateVertex z a 3) 3 t,Q))) t := by
  simp only [nativeFrame_last_line]
  exact actual_last_direction_ODE S hS p z (GG14Data.ofActual S hS p z hz) Q a ha t ht

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_native_last_direction_ODE
