import KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingPositiveWinding
import KnotHolonomy.ContractRevision20261110.SourceUniformNormalError
import KnotHolonomy.ContractRevision20261110.SourcePositiveNormalRatio

/-! The original outgoing tube and the original selected adapted chart
supply one actual normal ratio neighborhood. Every input estimate is
derived from the same S, its original smooth geometry and its original
positive normal convention. The radius precedes all fibre variables. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalRatio
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalWinding
open KnotHolonomy.ContractRevision20261029
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open SourceOriginalOutgoingPositiveWinding SourceUniformNormalError SourcePositiveNormalRatio
open SourceOriginalEndTubeOrientations

variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

def originalOutgoingComplexParameter (z : Model 2) (hz : 0<z 1)
    (q : Model 2 × ℂ) : Ambient d :=
  originalOutgoingTubeParameter d z hz (q.1,Complex.orthonormalBasisOneI.repr q.2)

def originalOutgoingComplexChartSource (C : AdaptedNormalChart G)
    (z : Model 2) (hz : 0<z 1) : Set (Model 2 × ℂ) :=
  originalOutgoingComplexParameter (d := d) z hz ⁻¹' C.chart.target

theorem originalOutgoingComplexParameter_smooth (z : Model 2) (hz : 0<z 1) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff 𝓘(ℝ,Model 2 × ℂ) (𝓡 4) ∞
      (originalOutgoingComplexParameter (d := d) z hz) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hq : ContDiff ℝ ∞ (fun q : Model 2 × ℂ =>
      (q.1,Complex.orthonormalBasisOneI.repr q.2)) :=
    contDiff_fst.prodMk (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  exact (originalOutgoingTubeParameter_smooth d G z hz).comp hq.contMDiff

theorem originalOutgoingComplexChartSource_isOpen (C : AdaptedNormalChart G)
    (z : Model 2) (hz : 0<z 1) :
    IsOpen (originalOutgoingComplexChartSource G C z hz) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact C.chart.open_target.preimage (originalOutgoingComplexParameter_smooth G z hz).continuous

def originalOutgoingNormalFamily (C : AdaptedNormalChart G)
    (z : Model 2) (hz : 0<z 1) (q : Model 2 × ℂ) : ℂ :=
  normalComplexCLM (normalProjection (originalEndTubeChartMap G C true z hz
    (q.1,Complex.orthonormalBasisOneI.repr q.2)))

theorem originalOutgoingNormalFamily_smoothOn (C : AdaptedNormalChart G)
    (z : Model 2) (hz : 0<z 1) :
    ContDiffOn ℝ ∞ (originalOutgoingNormalFamily G C z hz)
      (originalOutgoingComplexChartSource G C z hz) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro q hq
  have hInv := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hq)
  have hF : ContDiffAt ℝ ∞
      (fun q : Model 2 × ℂ => C.chart.symm (originalOutgoingComplexParameter (d := d) z hz q)) q :=
    (hInv.comp q (originalOutgoingComplexParameter_smooth G z hz).contMDiffAt).contDiffAt
  exact (normalComplexCLM.contDiff.contDiffAt.comp q
    (normalProjection.contDiff.contDiffAt.comp q hF)).contDiffWithinAt

theorem originalOutgoingNormalFamily_fiber (C : AdaptedNormalChart G)
    (z : Model 2) (hz : 0<z 1) (w : ℂ) :
    originalOutgoingNormalFamily G C z hz (z,w)=
      originalEndNormalComplexMap G C true z w := by
  rw [originalOutgoingNormalFamily,originalEndTubeChartMap_fiber]
  rfl

theorem originalOutgoingNormalFamily_smoothAt (C : AdaptedNormalChart G)
    (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d := d) true z 0∈C.chart.target) :
    ContDiffAt ℝ ∞ (originalOutgoingNormalFamily G C z hz) (z,0) := by
  have hcenter : (z,(0 : ℂ))∈originalOutgoingComplexChartSource G C z hz := by
    change originalOutgoingTubeParameter d z hz
      (z,Complex.orthonormalBasisOneI.repr (0 : ℂ))∈C.chart.target
    rwa [map_zero,originalOutgoingTubeParameter_zero]
  exact (originalOutgoingNormalFamily_smoothOn G C z hz).contDiffAt
    ((originalOutgoingComplexChartSource_isOpen G C z hz).mem_nhds hcenter)

theorem originalOutgoingNormalFamily_axis_eventually (C : AdaptedNormalChart G)
    (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d := d) true z 0∈C.chart.target) :
    ∀ᶠ u in 𝓝 z, originalOutgoingNormalFamily G C z hz (u,0)=0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let Q : Model 2 → Ambient d := fun u => originalOutgoingTubeParameter d z hz (u,0)
  have hQ : Continuous Q := (originalOutgoingTubeParameter_smooth d G z hz).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hQz : Q z∈C.chart.target := by
    dsimp only [Q]
    rwa [originalOutgoingTubeParameter_zero]
  have hnear : ∀ᶠ u in 𝓝 z, Q u∈C.chart.target :=
    hQ.continuousAt.eventually (C.chart.open_target.mem_nhds hQz)
  filter_upwards [hnear] with u hu
  have hn : normalProjection (C.chart.symm (Q u))=0 := by
    have hcoords : C.chart.symm (Q u) 2=0 ∧ C.chart.symm (Q u) 3=0 := by
      apply (C.surface_iff _ (C.chart.map_target hu)).mp
      rw [C.chart.right_inv hu]
      exact ⟨originalOutgoingSurfaceParameter d z hz u,
        originalOutgoingSurfaceParameter_ambient d z hz u⟩
    simp [normalProjection,EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left,hcoords.1,hcoords.2]
  change normalComplexCLM (normalProjection (C.chart.symm
    (originalOutgoingTubeParameter d z hz (u,Complex.orthonormalBasisOneI.repr 0))))=0
  rw [map_zero]
  change normalComplexCLM (normalProjection (C.chart.symm (Q u)))=0
  rw [hn,map_zero]

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

theorem exists_actualOutgoingNormalRatio_neighborhood
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
    let f := originalOutgoingNormalFamily S.completion C z hz
    let J := originalEndNormalComplexDerivative S.completion C true z
    ∃ r : ℝ, 0<r ∧ ∀ u : Model 2, dist u z<r →
      f (u,0)=0 ∧ ∀ w : ℂ, w≠0 → ‖w‖<r →
        ‖f (u,w)-J w‖≤(linearGap J/2)*‖w‖ ∧
        0<(f (u,w)/(linearCoefficient J*w)).re := by
  let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
  let f := originalOutgoingNormalFamily S.completion C z hz
  let J := originalEndNormalComplexDerivative S.completion C true z
  have hp : originalEndTube (d := d) true z 0∈C.chart.target := by
    have he : originalEndTube (d := d) true z 0=
        surfaceMap d (surfaceEndPoint (d := d) true z) := by
      rw [←originalOutgoingTubeParameter_zero d z hz,
        ←originalOutgoingSurfaceParameter_ambient d z hz z,
        originalOutgoingSurfaceParameter_zero]
    rw [he]
    exact hS.metric.2.1.1 (surfaceEndPoint (d := d) true z)
  have hf : ContDiffAt ℝ ∞ f (z,0) :=
    originalOutgoingNormalFamily_smoothAt S.completion C z hz hp
  let D := fderiv ℝ f (z,0)
  have hd : HasFDerivAt f D (z,0) := (hf.differentiableAt (by simp)).hasFDerivAt
  have hdJ : D.comp (ContinuousLinearMap.inr ℝ (Model 2) ℂ)=J := by
    have hcomp := hd.comp (0 : ℂ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (0 : ℂ))
    change HasFDerivAt (fun w : ℂ => f (z,w))
      (D.comp (ContinuousLinearMap.inr ℝ (Model 2) ℂ)) 0 at hcomp
    have he : (fun w : ℂ => f (z,w))=originalEndNormalComplexMap S.completion C true z :=
      funext (originalOutgoingNormalFamily_fiber S.completion C z hz)
    rw [he] at hcomp
    exact hcomp.unique (originalEndNormalComplexMap_data S.completion C true z hz hp).2.2.1
  have hD (w : ℂ) : D (0,w)=J w := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hdJ
  have hJ : 0<(realMatrix J).det :=
    actualOriginalOutgoingNormalComplexDerivative_positive S hS hPositive z hz
  have hgap : 0<linearGap J/2 := half_pos (linearGap_pos J hJ.ne')
  obtain ⟨re,hre,herror⟩ := exists_uniform_normal_error_radius f z D
    (hf.of_le (by simp)) hd (linearGap J/2) hgap
  obtain ⟨ra,hra,haxis⟩ := Metric.mem_nhds_iff.mp
    (originalOutgoingNormalFamily_axis_eventually S.completion C z hz hp)
  refine ⟨min re ra,lt_min hre hra,?_⟩
  intro u hu
  have hzaxis : f (u,0)=0 := haxis (Metric.mem_ball.mpr (hu.trans_le (min_le_right _ _)))
  refine ⟨hzaxis,?_⟩
  intro w hw hwr
  have he := herror u (hu.trans_le (min_le_left _ _)) w (hwr.trans_le (min_le_left _ _))
  rw [hzaxis,sub_zero,hD] at he
  exact ⟨he,positive_normal_ratio_re_pos J hJ (f (u,w)) w hw he⟩

theorem exists_actualOutgoingNormalRatio_smooth_neighborhood
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
    let f := originalOutgoingNormalFamily S.completion C z hz
    let J := originalEndNormalComplexDerivative S.completion C true z
    ∃ r : ℝ, 0<r ∧
      ContDiffOn ℝ ∞ f (Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r) ∧
      (Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r) ⊆
        originalOutgoingComplexChartSource S.completion C z hz ∧
      ∀ u : Model 2, dist u z<r → f (u,0)=0 ∧
        ∀ w : ℂ, w≠0 → ‖w‖<r →
          ‖f (u,w)-J w‖≤(linearGap J/2)*‖w‖ ∧
          0<(f (u,w)/(linearCoefficient J*w)).re := by
  let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
  obtain ⟨re,hre,hreall⟩ := exists_actualOutgoingNormalRatio_neighborhood S hS hPositive z hz
  have hcenter : (z,(0 : ℂ))∈originalOutgoingComplexChartSource S.completion C z hz := by
    change originalOutgoingTubeParameter d z hz
      (z,Complex.orthonormalBasisOneI.repr (0 : ℂ))∈C.chart.target
    rw [map_zero,←originalOutgoingSurfaceParameter_ambient d z hz z,
      originalOutgoingSurfaceParameter_zero]
    exact hS.metric.2.1.1 (surfaceEndPoint (d := d) true z)
  obtain ⟨rd,hrd,hdom⟩ := Metric.mem_nhds_iff.mp
    ((originalOutgoingComplexChartSource_isOpen S.completion C z hz).mem_nhds hcenter)
  let r := min re rd
  have hr : 0<r := lt_min hre hrd
  have hbox : (Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r) ⊆
      originalOutgoingComplexChartSource S.completion C z hz := by
    intro q hq
    apply hdom
    rw [Metric.mem_ball,Prod.dist_eq]
    exact (max_lt_iff.mpr ⟨Metric.mem_ball.mp hq.1,Metric.mem_ball.mp hq.2⟩).trans_le
      (min_le_right _ _)
  refine ⟨r,hr,(originalOutgoingNormalFamily_smoothOn S.completion C z hz).mono hbox,hbox,?_⟩
  intro u hu
  have h := hreall u (hu.trans_le (min_le_left _ _))
  refine ⟨h.1,?_⟩
  intro w hw hwr
  exact h.2 w hw (hwr.trans_le (min_le_left _ _))

end KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalRatio
