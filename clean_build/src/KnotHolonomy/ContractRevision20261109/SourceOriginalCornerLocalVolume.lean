import KnotHolonomy.ContractRevision20261109.SourceOriginalParameterCornerDensity
import KnotHolonomy.ContractRevision20261109.SourceCornerChartImageMeasure

/-! Local volume comparison with the original S.measure from its
original geometry condition. The parametrization need only be injective
on the actual measured set; no newly assumed global physical chart or
volume law is required. Actual cap sheets supply the local geometric
hypotheses in subsequent callers. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCornerLocalVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
open SourceCornerChartMeasure SourceChartMetricDensity SourcePositiveMetricGram
open SourceCornerInteriorDerivative SourceInteriorEuclideanCharts
open SourceOriginalParameterCornerDensity SourceCornerChartImageMeasure
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E4 H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M]

theorem originalS_parameter_image_eq_cornerDensity (hS : S.GeometryConditions)
    (g : ∀ z:M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (F : M → ASDGeometry.Complement S.completion) (p : M)
    (a : ASDGeometry.Complement S.completion)
    (Q : Set E4) (hQ : MeasurableSet Q)
    (hQchart : Q⊆cornerChartTarget I p) (hQi : Q⊆interior (range I))
    (hsource : ∀ w∈Q,F (cornerChartPoint I p w)∈(extChartAt (𝓡 4) a).source)
    (hinj : InjOn (F ∘ cornerChartPoint I p) Q)
    (hF : ∀ w∈Q,ContMDiffAt I (𝓡 4) ∞ F (cornerChartPoint I p w))
    (hg : ∀ w∈Q,∀ u v : TangentSpace I (cornerChartPoint I p w),
      g (cornerChartPoint I p w) u v=
        S.metricData.metric.tensor (F (cornerChartPoint I p w))
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) u)
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) v)) :
    S.measure ((F ∘ cornerChartPoint I p) '' Q)=∫⁻ w in Q,
      cornerChartDensity I (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p w := by
  have hdiff (w:E4) (hw:w∈Q) :
      ContMDiffAt 𝓘(ℝ,E4) (𝓡 4) ∞ (F ∘ cornerChartPoint I p) w := by
    have hz := cornerChartPoint_interior_target I p w (hQchart hw)
    have hcp : ContMDiffAt 𝓘(ℝ,E4) I ∞ (cornerChartPoint I p) w :=
      (euclideanChart_inverse_smooth I p).contMDiffAt
        ((euclideanChart I p).open_target.mem_nhds ⟨hQi hw,hz⟩)
    exact (hF w hw).comp w hcp
  rw [actualParameter_measure_image_gram S.completion S.metricData.metric S.measure
    hS.volume a (F ∘ cornerChartPoint I p) Q hQ hsource hinj hdiff]
  apply setLIntegral_congr_fun hQ
  intro w hw
  exact originalParameterDensity_eq_cornerDensity S I g F p w
    (hQchart hw) (hQi hw) (hF w hw) (hg w hw)

theorem originalS_parameter_image_eq_metricMeasure (hS : S.GeometryConditions)
    (g : ∀ z:M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (σ : Measure M) (p : M)
    (hσ : σ.restrict (chartAt H p).source=
      cornerChartMeasure I volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
    (F : M → ASDGeometry.Complement S.completion)
    (a : ASDGeometry.Complement S.completion)
    (Q : Set E4) (hQ : MeasurableSet Q)
    (hQchart : Q⊆cornerChartTarget I p) (hQi : Q⊆interior (range I))
    (hIm : MeasurableSet (cornerChartPoint I p '' Q))
    (hsource : ∀ w∈Q,F (cornerChartPoint I p w)∈(extChartAt (𝓡 4) a).source)
    (hinj : InjOn (F ∘ cornerChartPoint I p) Q)
    (hF : ∀ w∈Q,ContMDiffAt I (𝓡 4) ∞ F (cornerChartPoint I p w))
    (hg : ∀ w∈Q,∀ u v : TangentSpace I (cornerChartPoint I p w),
      g (cornerChartPoint I p w) u v=
        S.metricData.metric.tensor (F (cornerChartPoint I p w))
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) u)
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) v)) :
    S.measure (F '' (cornerChartPoint I p '' Q))=σ (cornerChartPoint I p '' Q) := by
  rw [←Set.image_comp]
  exact (originalS_parameter_image_eq_cornerDensity S I hS g F p a Q hQ
    hQchart hQi hsource hinj hF hg).trans
    (metricMeasure_chart_image I volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      g σ p hσ Q hQ hQchart hIm).symm

#print axioms originalS_parameter_image_eq_metricMeasure
end KnotHolonomy.ContractRevision20261109.SourceOriginalCornerLocalVolume
