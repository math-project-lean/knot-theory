import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14FourStage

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
local instance uniformBoundFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance uniformBoundFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance uniformBoundFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance uniformBoundFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem coordinateParameterDomain_isOpen (p : Completion.Surface d) (k : Fin 4) :
    IsOpen (coordinateParameterDomain S p k) :=
  (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts p).chart).preimage
    (coordinatePath_smooth k).continuous

/- This bound is PRODUCED from the original native open chart and its actual
smooth coefficient. Neither a uniform bound nor a solution is a hypothesis. -/
theorem actual_common_compact_parameter_bound (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : NNReal, ∀ k : Fin 4,
      Metric.closedBall (z,(0 : ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0 : ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M : ℝ) := by
  let D : Set (Model 4 × ℝ) := ⋂ k : Fin 4, coordinateParameterDomain S p k
  have hD : IsOpen D := isOpen_iInter_of_finite (fun k => coordinateParameterDomain_isOpen S p k)
  have hzD : (z,(0 : ℝ)) ∈ D := by
    simp only [D, Set.mem_iInter, coordinateParameterDomain, Set.mem_preimage, coordinatePath_zero]
    intro k
    exact hz
  obtain ⟨R,hR,hRB⟩ := Metric.isOpen_iff.mp hD (z,(0 : ℝ)) hzD
  let r : ℝ := R/2
  have hr : 0 < r := half_pos hR
  have hKD : Metric.closedBall (z,(0 : ℝ)) r ⊆ D := by
    intro w hw
    apply hRB
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by dsimp [r]; linarith))
  have hsub (k : Fin 4) : Metric.closedBall (z,(0 : ℝ)) r ⊆ coordinateParameterDomain S p k :=
    fun w hw => Set.mem_iInter.mp (hKD hw) k
  have hb (k : Fin 4) : ∃ K : NNReal, ∀ w ∈ Metric.closedBall (z,(0 : ℝ)) r,
      ‖coordinateOperator S hS p k w‖ ≤ (K : ℝ) := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (z,(0 : ℝ)) r).exists_bound_of_continuousOn
      ((coordinateOperator_smooth S hS p k).continuousOn.mono (hsub k))
    refine ⟨⟨max C 0,le_max_right _ _⟩,?_⟩
    intro w hw
    exact (hC w hw).trans (le_max_left _ _)
  choose K hK using hb
  refine ⟨r,hr,∑ k : Fin 4, K k,?_⟩
  intro k
  refine ⟨hsub k,?_⟩
  intro w hw
  have hsum : (K k : ℝ) ≤ ∑ i : Fin 4, (K i : ℝ) :=
    Finset.single_le_sum (fun i hi => (K i).property) (Finset.mem_univ k)
  exact (hK k w hw).trans (by simpa only [NNReal.coe_sum] using hsum)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateParameterDomain_isOpen
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actual_common_compact_parameter_bound
