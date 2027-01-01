import KnotHolonomy.ContractRevision20261109.SourceCornerInteriorDerivative
import KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure

/-! Actual original S.measure, rather than a new measure input, supplies
its volume law on any genuine smooth physical chart. The SAME local
pullback metric determines the exact corner density in that chart.
Applying this to the actual cap local sheets is a separate next step. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalParameterCornerDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
open KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure
open SourceCornerChartMeasure SourceChartMetricDensity SourcePositiveMetricGram
open SourceCornerInteriorDerivative SourceInteriorEuclideanCharts

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E4 H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M]

theorem actualParameterGram_eq_cornerGram
    (g : ∀ z:M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (F : M → ASDGeometry.Complement S.completion) (p : M) (w : E4)
    (hw : w∈cornerChartTarget I p) (hi : w∈interior (range I))
    (hf : ContMDiffAt I (𝓡 4) ∞ F (cornerChartPoint I p w))
    (hg : ∀ u v : TangentSpace I (cornerChartPoint I p w),
      g (cornerChartPoint I p w) u v=
        S.metricData.metric.tensor (F (cornerChartPoint I p w))
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) u)
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) v)) :
    actualParameterGram S.completion S.metricData.metric (F ∘ cornerChartPoint I p) w=
      metricGram (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (metricChartTensor I g p (I.symm w)) := by
  have hz := cornerChartPoint_interior_target I p w hw
  have hcp : ContMDiffAt 𝓘(ℝ,E4) I ∞ (cornerChartPoint I p) w :=
    (euclideanChart_inverse_smooth I p).contMDiffAt
      ((euclideanChart I p).open_target.mem_nhds ⟨hi,hz⟩)
  have hd (u:E4) :
      actualParameterTangent S.completion (F ∘ cornerChartPoint I p) w u=
        mfderiv I (𝓡 4) F (cornerChartPoint I p w)
          (mfderiv I I (chartAt H p).symm (I.symm w) u) := by
    unfold actualParameterTangent
    rw [mfderiv_comp w (hf.mdifferentiableAt (by simp)) (hcp.mdifferentiableAt (by simp)),
      cornerChartPoint_interior_derivative I p w hw hi]
    rfl
  ext i j
  change S.metricData.metric.tensor (F (cornerChartPoint I p w))
    (actualParameterTangent S.completion (F ∘ cornerChartPoint I p) w
      (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (actualParameterTangent S.completion (F ∘ cornerChartPoint I p) w
      (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      g (cornerChartPoint I p w)
        (mfderiv I I (chartAt H p).symm (I.symm w) (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (mfderiv I I (chartAt H p).symm (I.symm w) (EuclideanSpace.basisFun (Fin 4) ℝ j))
  rw [hd,hd]
  exact (hg _ _).symm

theorem originalParameterDensity_eq_cornerDensity
    (g : ∀ z:M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (F : M → ASDGeometry.Complement S.completion) (p : M) (w : E4)
    (hw : w∈cornerChartTarget I p) (hi : w∈interior (range I))
    (hf : ContMDiffAt I (𝓡 4) ∞ F (cornerChartPoint I p w))
    (hg : ∀ u v : TangentSpace I (cornerChartPoint I p w),
      g (cornerChartPoint I p w) u v=
        S.metricData.metric.tensor (F (cornerChartPoint I p w))
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) u)
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) v)) :
    ENNReal.ofReal (Real.sqrt (actualParameterGram S.completion S.metricData.metric
      (F ∘ cornerChartPoint I p) w).det)=
      cornerChartDensity I (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p w := by
  rw [actualParameterGram_eq_cornerGram S I g F p w hw hi hf hg]
  rfl

theorem originalS_measure_image_eq_cornerDensity (hS : S.GeometryConditions)
    (g : ∀ z:M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (F : M → ASDGeometry.Complement S.completion) (p : M)
    (e : OpenPartialHomeomorph E4 (ASDGeometry.Complement S.completion))
    (he : ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ e e.source)
    (heq : (e:E4→ASDGeometry.Complement S.completion)=F ∘ cornerChartPoint I p)
    (Q : Set E4) (hQ : MeasurableSet Q) (hQe : Q⊆e.source)
    (hQchart : Q⊆cornerChartTarget I p) (hQi : Q⊆interior (range I))
    (hF : ∀ w∈Q,ContMDiffAt I (𝓡 4) ∞ F (cornerChartPoint I p w))
    (hg : ∀ w∈Q,∀ u v : TangentSpace I (cornerChartPoint I p w),
      g (cornerChartPoint I p w) u v=
        S.metricData.metric.tensor (F (cornerChartPoint I p w))
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) u)
          (mfderiv I (𝓡 4) F (cornerChartPoint I p w) v)) :
    S.measure (e '' Q)=∫⁻ w in Q,
      cornerChartDensity I (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p w := by
  rw [actualPartialChart_measure_image S.completion S.metricData.metric S.measure hS.volume
    e he Q hQ hQe]
  apply setLIntegral_congr_fun hQ
  intro w hw
  rw [heq]
  exact originalParameterDensity_eq_cornerDensity S I g F p w
    (hQchart hw) (hQi hw) (hF w hw) (hg w hw)

#print axioms originalS_measure_image_eq_cornerDensity
end KnotHolonomy.ContractRevision20261109.SourceOriginalParameterCornerDensity
