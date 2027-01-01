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
local instance prefixEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance prefixEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


def prefixClock (a : Fin 4 → ℝ) (m : ℕ) : Fin 4 → ℝ :=
  fun i => if i.val < m then a i else 0

theorem prefixClock_apply (a : Fin 4 → ℝ) (m : ℕ) (i : Fin 4) :
    prefixClock a m i = if i.val < m then a i else 0 := rfl

def prefixFrame (Q : ActualModelEnd) (m : ℕ) (a : Fin 4 → ℝ) : ActualModelEnd :=
  fourCoordinateFrame S hS p z (prefixClock a m,Q)

theorem coordinateVertex_prefix_update (a : Fin 4 → ℝ) (k : Fin 4)
    (t : ℝ) (m : ℕ) (hm : m ≤ k.val) :
    coordinateVertex z (prefixClock (Function.update a k t) (k.val+1)) m =
      coordinateVertex z a m := by
  unfold coordinateVertex
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i.val < m
  · have hik : i ≠ k := by intro he; subst i; omega
    have him : i.val < k.val+1 := by omega
    simp only [if_pos h,prefixClock_apply,if_pos him,Function.update_of_ne hik]
  · simp only [if_neg h]

/-- The genuinely produced four-stage frame at truncated clocks equals
the exact current stage, with all later zero clocks eliminated. -/
theorem prefixFrame_step_line (Q : ActualModelEnd) (a : Fin 4 → ℝ)
    (k : Fin 4) (t : ℝ) :
    prefixFrame S hS p z Q (k.val+1) (Function.update a k t) =
      stageCurve S hS p z Q a k t := by
  have hv (m : ℕ) (hm : m ≤ k.val) := coordinateVertex_prefix_update z a k t m hm
  fin_cases k <;>
    (norm_num at hv
     simp [prefixFrame,fourCoordinateFrame,coordinateStepFactor,prefixClock_apply,
       hv,stageCurve,stageInitial,endpointWithInitialFrame,scaledEndpoint_zero])

/-- Every intermediate production stage has its actual current-direction
ODE. This is not all-direction parallelism of the FINAL frame. -/
theorem actual_prefix_coordinate_ODE
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (a : Fin 4 → ℝ)
    (ha : a ∈ fixedClockBox (GG14Data.ofActual S hS p z hz).clockRadius)
    (k : Fin 4) (t : ℝ)
    (ht : t ∈ Ioo (-2*(GG14Data.ofActual S hS p z hz).clockRadius)
      (2*(GG14Data.ofActual S hS p z hz).clockRadius)) :
    HasDerivAt (fun τ => prefixFrame S hS p z Q (k.val+1) (Function.update a k τ))
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp
        (prefixFrame S hS p z Q (k.val+1) (Function.update a k t))) t := by
  simp only [prefixFrame_step_line]
  exact (GG14Data.ofActual S hS p z hz).stage_ODE a ha k
    (stageInitial S hS p z Q a k) t ht

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.prefixFrame_step_line
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_prefix_coordinate_ODE
