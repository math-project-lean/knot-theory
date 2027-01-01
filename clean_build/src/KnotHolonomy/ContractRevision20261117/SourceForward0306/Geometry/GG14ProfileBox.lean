import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14Radius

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
local instance profileBoxFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance profileBoxFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance profileBoxFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance profileBoxFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def uniformScaledBaseBox (z : Model 4) (r : ℝ) : Set (Model 4 × ℝ) :=
  Metric.ball (z,(0 : ℝ)) (r/2)

theorem uniformScaled_map_compact (z b : Model 4) {r t s : ℝ} (hr : 0 < r)
    (hbt : (b,t) ∈ uniformScaledBaseBox z r) (hs : s ∈ Ioo (-1 : ℝ) 2) :
    (b,t*s) ∈ Metric.closedBall (z,(0 : ℝ)) r := by
  have hd := Metric.mem_ball.mp hbt
  rw [Prod.dist_eq] at hd
  have hb : dist b z < r/2 := (max_lt_iff.mp hd).1
  have ht : |t| < r/2 := by
    simpa only [Real.dist_eq, sub_zero] using (max_lt_iff.mp hd).2
  have hsabs : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1],hs.2.le⟩
  rw [Metric.mem_closedBall, Prod.dist_eq]
  apply max_le
  · change dist b z ≤ r
    linarith
  · change dist (t*s) 0 ≤ r
    rw [Real.dist_eq, sub_zero, abs_mul]
    have hm := mul_le_mul ht.le hsabs (abs_nonneg s) (by positivity : (0:ℝ) ≤ r/2)
    nlinarith

theorem uniformScaledBox_domain (p : Completion.Surface d) (z : Model 4)
    {r : ℝ} (hr : 0 < r) (k : Fin 4)
    (hK : Metric.closedBall (z,(0 : ℝ)) r ⊆ coordinateParameterDomain S p k) :
    uniformScaledBaseBox z r ×ˢ Ioo (-1 : ℝ) 2 ⊆ scaledCoordinateDomain S p k := by
  intro w hw
  exact hK (uniformScaled_map_compact z w.1.1 hr hw.1 hw.2)

theorem uniformScaledProfile_bound (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4) {r : ℝ} (hr : 0 < r) (M : NNReal) (k : Fin 4)
    (hK : Metric.closedBall (z,(0 : ℝ)) r ⊆ coordinateParameterDomain S p k)
    (hM : ∀ w ∈ Metric.closedBall (z,(0 : ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    {b : Model 4} {t : ℝ} (hbt : (b,t) ∈ uniformScaledBaseBox z r) :
    ‖scaledCoefficientProfile S hS p k (b,t)‖ ≤ |t| * (M:ℝ) := by
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro s hs
    constructor <;> linarith [hs.1,hs.2]
  have hbox := uniformScaledBox_domain S p z hr k hK
  apply ((scaledCoefficientProfile S hS p k (b,t)).norm_le (mul_nonneg (abs_nonneg t) M.property)).mpr
  intro s
  have hp : scaledCoefficientProfile S hS p k (b,t) s =
      t • coordinateOperator S hS p k (b,t*(s:ℝ)) :=
    intervalProfile_apply (scaledCoordinateOperator S hS p k) 0 1
      (((scaledCoordinateOperator_smooth S hS p k).mono hbox).continuousOn) hI hbt s
  rw [hp, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM _ (uniformScaled_map_compact z b hr hbt (hI s.property))) (abs_nonneg t)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformScaled_map_compact
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformScaledBox_domain
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformScaledProfile_bound
