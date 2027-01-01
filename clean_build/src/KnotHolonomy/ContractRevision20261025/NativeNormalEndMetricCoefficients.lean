import KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureGluing

/-!
Actual metric coefficients needed before proving zero normal curvature on the
two product tails. No end integrability or frame/connection identification is
assumed. The statements below recover the SAME local normal connection from
the SAME cone metric and establish the actual time/spatial cross term on the
literal product ends. They also pin the original tube's zero section to the
original completed surface, in both raw and preferred frames.

The missing next comparison is differential: identify the geometric normal
connection in the actual original end tube with the product normal frame.
ProductEndNormalForm by itself is not silently rewritten as that connection
identity. No zero tail curvature, SurfaceIntegrable, Euler value, or end
framing correction is claimed by this module.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The actual positive first normal ray in the original four coordinates. -/
def normalRay (x : Model 2) (r : ℝ) : Model 4 :=
  axisCoordinates x + r • EuclideanSpace.basisFun (Fin 4) ℝ 2

/-- The actual angular velocity at that ray, with the positive Cartan sign. -/
def rayAngularVector (r : ℝ) : Model 4 :=
  r • EuclideanSpace.basisFun (Fin 4) ℝ 3

private theorem base_axis (x : Model 2) : baseCoordinates (axisCoordinates x) = x := by
  ext i
  fin_cases i <;> simp [baseCoordinates, axisCoordinates, EuclideanSpace.basisFun_apply]

private theorem base_ray (x : Model 2) (r : ℝ) :
    baseCoordinates (normalRay x r) = x := by
  ext i
  fin_cases i <;> simp [baseCoordinates, normalRay, axisCoordinates,
    EuclideanSpace.basisFun_apply]

private theorem base_rayAngular (r : ℝ) : baseCoordinates (rayAngularVector r) = 0 := by
  ext i
  fin_cases i <;> simp [baseCoordinates, rayAngularVector, EuclideanSpace.basisFun_apply]

private theorem ray_radius_sq (x : Model 2) (r : ℝ) :
    (normalRadius (normalRay x r)) ^ 2 = r ^ 2 := by
  have he : normalRadius (normalRay x r) = Real.sqrt (r ^ 2) := by
    simp [normalRadius, normalRay, axisCoordinates, EuclideanSpace.basisFun_apply]
  rw [he, Real.sq_sqrt (sq_nonneg r)]

theorem normalRay_off_axis (x : Model 2) (r : ℝ) (hr : r ≠ 0) :
    ¬ ((normalRay x r) 2 = 0 ∧ (normalRay x r) 3 = 0) := by
  intro h
  apply hr
  simpa [normalRay, axisCoordinates, EuclideanSpace.basisFun_apply] using h.1

/-- In the original cone tensor, the mixed horizontal/angular coefficient
is exactly r^2/nu^2 times the supplied normal connection. -/
theorem coneTensor_horizontal_angular (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (x v : Model 2) (r : ℝ) (hr : r ≠ 0) :
    coneTensor n b a (normalRay x r) (axisCoordinates v) (rayAngularVector r) =
      (r ^ 2 / (n : ℝ) ^ 2) * a x v := by
  have hrad : radialCoefficient (normalRay x r) (axisCoordinates v) = 0 := by
    simp [radialCoefficient, normalRay, axisCoordinates, EuclideanSpace.basisFun_apply]
  have hangle : angularCoefficient (normalRay x r) (axisCoordinates v) = 0 := by
    simp [angularCoefficient, normalRay, axisCoordinates, EuclideanSpace.basisFun_apply]
  have hrotation : angularCoefficient (normalRay x r) (rayAngularVector r) = 1 := by
    simpa [angularCoefficient, normalRay, rayAngularVector, axisCoordinates,
      EuclideanSpace.basisFun_apply, pow_two] using div_self (mul_ne_zero hr hr)
  unfold coneTensor
  rw [base_ray, base_axis, base_rayAngular, hrad, hangle, hrotation, ray_radius_sq]
  simp only [map_zero, zero_mul, zero_add, add_zero, mul_one]

/-- The original geometric hypotheses determine each local normal connection
coefficient from a literal off-axis metric cross term. No arbitrary coefficient
or alternate metric is substituted. -/
theorem original_normalConnection_from_metric
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (x v : Model 2) (r : ℝ) (hr : r ≠ 0)
    (hz : normalRay x r ∈ (S.metricData.normalCharts s).chart.source) :
    S.metricData.normalConnections s x v =
      ((nu : ℝ) ^ 2 / r ^ 2) *
        S.metricData.metric.tensor
          (normalChartPoint S.completion (S.metricData.normalCharts s)
            (normalRay x r) hz (normalRay_off_axis x r hr))
          (normalChartVector S.completion (S.metricData.normalCharts s)
            (normalRay x r) hz (normalRay_off_axis x r hr) (axisCoordinates v))
          (normalChartVector S.completion (S.metricData.normalCharts s)
            (normalRay x r) hz (normalRay_off_axis x r hr) (rayAngularVector r)) := by
  rw [hS.metric.2.1.2.2 s (normalRay x r) hz (normalRay_off_axis x r hr)
    (axisCoordinates v) (rayAngularVector r),
    coneTensor_horizontal_angular nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) x v r hr]
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS.metric.1
  field_simp [hr, hn] <;> ring

private theorem patchedConeInner_zero_left (L : Representative) (n : ℝ)
    (p : KnotHolonomy.Family.KnotComplement.Complement L)
    (v : TangentSpace (𝓡 3) p) : patchedConeInner L n p 0 v = 0 := by
  simpa only [zero_smul, zero_mul] using
    patchedConeInner_smul_left L n 0 p (0 : TangentSpace (𝓡 3) p) v

/-- Exact orthogonality of the original outward time direction and any
original spatial end vector. Incoming signed global time is a separate
first-order convention; this literal product metric identity changes no sign. -/
theorem original_endMetric_time_spatial_zero
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (a : ℝ) (v : TangentSpace (𝓡 3) p.1) :
    S.metricData.metric.tensor (endPoint S.completion side p hp)
      (endVector S.completion side p hp (0, a))
      (endVector S.completion side p hp (v, 0)) = 0 := by
  rw [hS.metric.2.2 side p ht hp (0, a) (v, 0)]
  have hz : endSpatialVector S.completion side p hp (0, a) = 0 := by
    change (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) side) → UnitS3)
      (endBoundaryPoint S.completion side p hp)).inverse 0 = 0
    exact map_zero _
  rw [hz, patchedConeInner_zero_left]
  simp

/-- The actual pure time coefficient is the original product coefficient. -/
theorem original_endMetric_time_time
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (a b : ℝ) :
    S.metricData.metric.tensor (endPoint S.completion side p hp)
      (endVector S.completion side p hp (0, a))
      (endVector S.completion side p hp (0, b)) = a * b := by
  rw [hS.metric.2.2 side p ht hp (0, a) (0, b)]
  have hz : endSpatialVector S.completion side p hp (0, a) = 0 := by
    change (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) side) → UnitS3)
      (endBoundaryPoint S.completion side p hp)).inverse 0 = 0
    exact map_zero _
  rw [hz, patchedConeInner_zero_left, add_zero]

/-- Both original raw tubes have exactly the specified completed surface as
their zero section; no replacement end map is introduced. -/
theorem originalEndTube_zero (side : Bool) (z : Model 2) :
    originalEndTube (d := d) side z 0 =
      Completion.surfaceMap d (surfaceEndPoint (d := d) side z) := by
  cases side <;> simp [originalEndTube, surfaceEndPoint, tubeMap_zero]

theorem preferredEndTube_zero (frame : PreferredFraming.Output K)
    (side : Bool) (z : Model 2) :
    preferredEndTube (d := d) frame side z 0 =
      Completion.surfaceMap d (surfaceEndPoint (d := d) side z) := by
  have hz : preferredEndNormalRotation frame side z 0 = 0 := by
    cases side <;> simp [preferredEndNormalRotation]
  rw [preferredEndTube, hz, originalEndTube_zero]

/-- Only the two actual position clauses of EndNormalFrameComparisonOutput.
PositiveOrthogonal for the differential normal transition is not asserted. -/
theorem original_end_frame_position
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (frame : PreferredFraming.Output K) (preferred side : Bool) (z : Model 2) :
    let tube := if preferred then preferredEndTube (d := d) frame else originalEndTube (d := d)
    let p := surfaceEndPoint (d := d) side z
    let C := S.metricData.normalCharts p
    tube side z 0 = Completion.surfaceMap d p ∧ tube side z 0 ∈ C.chart.target := by
  dsimp only
  have he : (if preferred then preferredEndTube (d := d) frame else originalEndTube (d := d))
      side z 0 = Completion.surfaceMap d (surfaceEndPoint (d := d) side z) := by
    cases preferred
    · exact originalEndTube_zero side z
    · exact preferredEndTube_zero frame side z
  refine ⟨he, ?_⟩
  rw [he]
  exact hS.metric.2.1.1 (surfaceEndPoint (d := d) side z)

end KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients
