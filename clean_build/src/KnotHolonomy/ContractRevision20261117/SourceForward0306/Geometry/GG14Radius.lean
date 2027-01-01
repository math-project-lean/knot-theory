import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14ClockBox
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14UniformBound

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
local instance radiusFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance radiusFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance radiusFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance radiusFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def uniformClockRadius (r : ℝ) (M : NNReal) : ℝ :=
  min (r/(16*nativeClockSize))
    (1/(8*((M:ℝ)+1)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)))

theorem uniformClockRadius_bounds {r : ℝ} (hr : 0 < r) (M : NNReal) :
    0 < uniformClockRadius r M ∧
    uniformClockRadius r M*nativeClockSize ≤ r/16 ∧
    uniformClockRadius r M*((M:ℝ)+1)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1) ≤ 1/8 := by
  have hL := nativeClockSize_pos
  have hM : 0 ≤ (M:ℝ) := M.property
  have hN : 0 ≤ ‖ContinuousLinearMap.id ℝ AdjointModel‖ := norm_nonneg _
  have hden : 0 < 8*((M:ℝ)+1)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1) := by positivity
  have hfirst : 0 < r/(16*nativeClockSize) := div_pos hr (by positivity)
  have hsecond : 0 < 1/(8*((M:ℝ)+1)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)) := one_div_pos.mpr hden
  have hδ : 0 < uniformClockRadius r M := lt_min hfirst hsecond
  have hδr := (le_div_iff₀ (show 0 < 16*nativeClockSize by positivity)).mp
    (min_le_left (r/(16*nativeClockSize)) (1/(8*((M:ℝ)+1)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1))))
  have hδM := (le_div_iff₀ hden).mp
    (min_le_right (r/(16*nativeClockSize)) (1/(8*((M:ℝ)+1)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1))))
  change uniformClockRadius r M * (16*nativeClockSize) ≤ r at hδr
  change uniformClockRadius r M * (8*((M:ℝ)+1)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)) ≤ 1 at hδM
  exact ⟨hδ,by nlinarith,by nlinarith⟩

theorem uniformClockRadius_Picard_and_Volterra {r : ℝ} (hr : 0 < r) (M : NNReal) :
    (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*uniformClockRadius r M) ≤ 1 ∧
    2*uniformClockRadius r M*(M:ℝ) < 1 := by
  obtain ⟨hδ,hgeo,hsize⟩ := uniformClockRadius_bounds hr M
  have hM : 0 ≤ (M:ℝ) := M.property
  have hN : 0 ≤ ‖ContinuousLinearMap.id ℝ AdjointModel‖ := norm_nonneg _
  have hP : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1) ≤
      ((M:ℝ)+1)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1) := by nlinarith
  have hMP : (M:ℝ) ≤ ((M:ℝ)+1)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1) := by
    nlinarith [mul_nonneg hM hN]
  have h₁ := mul_le_mul_of_nonneg_left hP hδ.le
  have h₂ := mul_le_mul_of_nonneg_left hMP hδ.le
  constructor <;> nlinarith

/- One fixed positive radius and all required coefficient bounds are actually
produced from the same original B and native source point. -/
theorem actual_uniform_clock_data (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) :
    ∃ (r : ℝ) (M : NNReal) (δ : ℝ), 0 < r ∧ 0 < δ ∧
      δ*nativeClockSize ≤ r/16 ∧
      (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1 ∧ 2*δ*(M:ℝ) < 1 ∧
      ∀ k : Fin 4,
        Metric.closedBall (z,(0 : ℝ)) r ⊆ coordinateParameterDomain S p k ∧
        ∀ w ∈ Metric.closedBall (z,(0 : ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ) := by
  obtain ⟨r,hr,M,hK⟩ := actual_common_compact_parameter_bound S hS p z hz
  obtain ⟨hδ,hgeo,hsize⟩ := uniformClockRadius_bounds hr M
  obtain ⟨hPic,hVol⟩ := uniformClockRadius_Picard_and_Volterra hr M
  exact ⟨r,M,uniformClockRadius r M,hr,hδ,hgeo,hPic,hVol,hK⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformClockRadius_bounds
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformClockRadius_Picard_and_Volterra
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actual_uniform_clock_data
