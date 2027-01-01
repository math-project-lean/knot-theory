import KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
import KnotHolonomy.ContractRevision20261025.NativePositiveNormalTransition

/-! Candidate intrinsic curvature of the SAME original normal bundle.
The positive normal convention is an explicit original geometric hypothesis;
this module does not construct that convention, an integrability estimate,
a Thom form, an Euler/intersection comparison or a characteristic integer. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions

namespace KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureGluing
open NativeNormalCurvatureTensor NativePositiveNormalTransition
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The original derivative compatibility, on its actual overlap, implies
the curvature transformation law for the original local connections. -/
theorem original_transition_curvature (G : Completion.Geometry d)
    (D : MetricData G) (hD : NormalConnectionCompatibility G D)
    (hA : ∀ s, ContDiff ℝ ∞ (D.normalConnections s))
    (s t : Completion.Surface d) (x u v : Model 2)
    (hx : axisCoordinates x ∈ (D.normalCharts s).chart.source)
    (hy : (D.normalCharts s).chart (axisCoordinates x) ∈ (D.normalCharts t).chart.target) :
    let b := baseTransition G (D.normalCharts s) (D.normalCharts t)
    localNormalCurvature (D.normalConnections s) x u v =
      localNormalCurvature (D.normalConnections t) (b x)
        (fderiv ℝ b x u) (fderiv ℝ b x v) := by
  let g := normalTransition G (D.normalCharts s) (D.normalCharts t)
  let b := baseTransition G (D.normalCharts s) (D.normalCharts t)
  let w : Model 2 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hw : w ≠ 0 := by
    intro h
    have he := congrArg (fun z : Model 2 => z 0) h
    simp [w] at he
  have hnz : g x (normalQuarterTurn w) ≠ 0 :=
    positive_ne_zero (g x) (hD s t x hx hy).1 (quarterTurn_ne_zero hw)
  have hlaw : ∀ᶠ y in 𝓝 x, ∀ r z : Model 2,
      fderiv ℝ g y r z =
        (D.normalConnections s y r - D.normalConnections t (b y) (fderiv ℝ b y r)) •
          g y (normalQuarterTurn z) := by
    filter_upwards [transition_overlap_eventually G (D.normalCharts s) (D.normalCharts t) x hx hy]
      with y hy
    intro r z
    exact compatible_transition_derivative G D hD s t y hy.1 hy.2 r z
  exact connection_transition_curvature (D.normalConnections s) (D.normalConnections t)
    b g normalQuarterTurn x u v w (hA s).contDiffAt (hA t).contDiffAt
    (baseTransition_smoothAt G (D.normalCharts s) (D.normalCharts t) x hx hy)
    (normalTransition_smoothAt G (D.normalCharts s) (D.normalCharts t) x hx hy) hnz hlaw

/-- Derivatives of the actual two surface base maps obey the actual transition
chain rule. No replacement tangent identification is assumed. -/
theorem normalChartBase_derivative_transition (S : ASDSetup.Raw.{u} d nu omega)
    (s t p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target)
    (ht : Completion.surfaceMap d p ∈ (S.metricData.normalCharts t).chart.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    let b := baseTransition S.completion (S.metricData.normalCharts s) (S.metricData.normalCharts t)
    ∀ v : TangentSpace (𝓡 2) p,
      mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S t) p v =
        fderiv ℝ b (normalChartBase S s p)
          (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S s) p v) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  let b := baseTransition S.completion (S.metricData.normalCharts s) (S.metricData.normalCharts t)
  dsimp only
  intro v
  have hx : axisCoordinates (normalChartBase S s p) ∈
      (S.metricData.normalCharts s).chart.source := by
    rw [normalChartBase_axis S s p hp]
    exact (S.metricData.normalCharts s).chart.map_target hp
  have hy : (S.metricData.normalCharts s).chart (axisCoordinates (normalChartBase S s p)) ∈
      (S.metricData.normalCharts t).chart.target := by
    rw [normalChartBase_chart S s p hp]
    exact ht
  have hb : ContMDiffAt 𝓘(ℝ,Model 2) 𝓘(ℝ,Model 2) ∞ b (normalChartBase S s p) :=
    contMDiffAt_iff_contDiffAt.mpr
      (baseTransition_smoothAt S.completion (S.metricData.normalCharts s)
        (S.metricData.normalCharts t) (normalChartBase S s p) hx hy)
  have hn : ∀ᶠ q in 𝓝 p,
      Completion.surfaceMap d q ∈ (S.metricData.normalCharts s).chart.target :=
    S.completion.surfaceEmbedding.isEmbedding.continuous.continuousAt.preimage_mem_nhds
      ((S.metricData.normalCharts s).chart.open_target.mem_nhds hp)
  have he : b ∘ normalChartBase S s =ᶠ[𝓝 p] normalChartBase S t :=
    hn.mono (fun q hq => normalChartBase_transition S s t q hq)
  have hd := he.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ,Model 2))
  have hc := mfderiv_comp_apply p (hb.mdifferentiableAt (by simp))
    ((normalChartBase_smoothAt S s p hp).mdifferentiableAt (by simp)) v
  rw [hd, mfderiv_eq_fderiv] at hc
  exact hc

/-- The actual chart curvature tensors coincide on every original overlap. -/
theorem chartCurvature_agrees (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S)
    (s t p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target)
    (ht : Completion.surfaceMap d p ∈ (S.metricData.normalCharts t).chart.target) :
    chartCurvature S s p = chartCurvature S t p := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  ext v
  rw [chartCurvature_apply, chartCurvature_apply]
  have hx : axisCoordinates (normalChartBase S s p) ∈
      (S.metricData.normalCharts s).chart.source := by
    rw [normalChartBase_axis S s p hp]
    exact (S.metricData.normalCharts s).chart.map_target hp
  have hy : (S.metricData.normalCharts s).chart (axisCoordinates (normalChartBase S s p)) ∈
      (S.metricData.normalCharts t).chart.target := by
    rw [normalChartBase_chart S s p hp]
    exact ht
  have hc := original_transition_curvature S.completion S.metricData hP.2
    hS.metric.2.1.2.1 s t (normalChartBase S s p)
    (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S s) p (v 0))
    (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S s) p (v 1)) hx hy
  dsimp only at hc
  rw [normalChartBase_transition S s t p hp,
    ← normalChartBase_derivative_transition S s t p hp ht (v 0),
    ← normalChartBase_derivative_transition S s t p hp ht (v 1)] at hc
  exact hc

/-- Pointwise selection from the original normal charts; overlap equality
proves that this is an intrinsic form on the original surface tangent bundle. -/
def actualNormalCurvature (S : ASDSetup.Raw.{u} d nu omega) : SurfaceTwoForm S.completion := by
  letI := S.completion.surfaceCharts
  intro p
  exact chartCurvature S p p

theorem actualNormalCurvature_represents (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    NormalCurvatureRepresents S (actualNormalCurvature S) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  intro s p hp
  dsimp only
  intro v
  have he := chartCurvature_agrees S hS hP p s p (hS.metric.2.1.1 p) hp
  change chartCurvature S p p v = _
  rw [he]
  exact chartCurvature_apply S s p v

theorem original_normal_curvature_exists (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    ∃ B : SurfaceTwoForm S.completion, NormalCurvatureRepresents S B :=
  ⟨actualNormalCurvature S,actualNormalCurvature_represents S hS hP⟩

end KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureGluing
