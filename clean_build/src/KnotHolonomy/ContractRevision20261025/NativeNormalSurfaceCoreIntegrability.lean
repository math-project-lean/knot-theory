import KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureGluing
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
Finite proper-source core integrability for the SAME actual normal curvature.

The original surfaceCoreDensity is evaluated in the proved smooth coordinate
frame of the original compact PuncturedSource. Its continuity is obtained from
the original normal-chart representation, the actual derivative chain rule,
and the smooth original normalConnections. The physical measure is unchanged.

This only closes the finite core conjunct. The two unbounded surface-end
IntegrableOn obligations remain visible in the final equivalence. There is no
assumed SurfaceIntegrable, Euler value, boundary transgression, or integer
output. The positive normal convention is the original geometric hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeNormalSurfaceCoreIntegrability

section LocalDerivativeEvaluation

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A local derivative evaluated on a genuinely smooth tangent field is smooth.
The proof uses one fixed tangent trivialization, not coordinates selected
independently at each point. -/
theorem localDerivative_evaluation_smoothAt
    (f : M → F) (V : ∀ q : M, TangentSpace I q) (p : M)
    (hf : ContMDiffAt I 𝓘(ℝ, F) ∞ f p)
    (hV : ContMDiffAt I I.tangent ∞ (T% V) p) :
    ContMDiffAt I 𝓘(ℝ, F) ∞ (fun q => mvfderiv I f q (V q)) p := by
  let e := trivializationAt E (TangentSpace I (M := M)) p
  have hd : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
      (fun q => (mvfderiv I f q).comp (e.symmL ℝ q)) p := by
    apply (hf.mfderiv_const (m := ∞) (by simp)).congr_of_eventuallyEq
    filter_upwards [] with q
    apply ContinuousLinearMap.ext
    intro v
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, e]
    rfl
  have hcoords := (Bundle.contMDiffAt_section (IB := I) p).mp hV
  change ContMDiffAt I 𝓘(ℝ, E) ∞
    (fun q => (e (⟨q, V q⟩ : TangentBundle I M)).2) p at hcoords
  apply (hd.clm_apply hcoords).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p)] with q hq
  change mvfderiv I f q (V q) = mvfderiv I f q (e.symmL ℝ q
    ((e (⟨q, V q⟩ : TangentBundle I M)).2))
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq,
    e.symmL_continuousLinearMapAt hq]

end LocalDerivativeEvaluation

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open NativeNormalCurvatureTensor NativeNormalCurvatureGluing
open KnotHolonomy.ContractRevision20261024.NativeProperSourceFrame

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The actual curvature pulled back by the literal core inclusion, with its
alternation proved from the original derivative difference. -/
def normalCoreForm (S : ASDSetup.Raw.{u} d nu omega) (p : PuncturedSource d) :
    (TangentSpace (𝓡∂ 2) p) [⋀^Fin 2]→L[ℝ] ℝ := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  let D := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
  refine
    { toContinuousMultilinearMap :=
        (actualNormalCurvature S (Completion.surfaceCore d p)).compContinuousLinearMap
          (fun _ => D)
      map_eq_zero_of_eq' := ?_ }
  intro v i j hij hne
  change localNormalCurvature
    (S.metricData.normalConnections (Completion.surfaceCore d p))
    (normalChartBase S (Completion.surfaceCore d p) (Completion.surfaceCore d p))
    (mfderiv (𝓡 2) 𝓘(ℝ, Model 2)
      (normalChartBase S (Completion.surfaceCore d p)) (Completion.surfaceCore d p) (D (v 0)))
    (mfderiv (𝓡 2) 𝓘(ℝ, Model 2)
      (normalChartBase S (Completion.surfaceCore d p)) (Completion.surfaceCore d p) (D (v 1))) = 0
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · change v 0 = v 1 at hij
    rw [hij]
    exact sub_self _
  · change v 1 = v 0 at hij
    rw [hij]
    exact sub_self _
  · exact (hne rfl).elim

theorem normalCoreForm_apply (S : ASDSetup.Raw.{u} d nu omega)
    (p : PuncturedSource d) :
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
      normalCoreForm S p v = actualNormalCurvature S (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  intro v
  rfl

def normalCoreFrameDensity (S : ASDSetup.Raw.{u} d nu omega)
    (p : PuncturedSource d) : ℝ :=
  normalCoreForm S p (sourceCoordinateFrame d p)

/-- No continuity of the original pointwise sourceBasis is used. The original
area-ratio law identifies the literal contract density with the smooth frame. -/
theorem surfaceCoreDensity_eq_frame (S : ASDSetup.Raw.{u} d nu omega)
    (p : PuncturedSource d) :
    surfaceCoreDensity S.completion (actualNormalCurvature S) p =
      normalCoreFrameDensity S p := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  change normalCoreForm S p (ASDCharacteristicNumbers.sourceBasis p) /
    properSourceReferenceArea d p (ASDCharacteristicNumbers.sourceBasis p) = _
  exact (properSourceFormRatio_any_frame d p (normalCoreForm S p)
    (ASDCharacteristicNumbers.sourceBasis p) (properSourceReferenceArea_basis_ne_zero d p)).trans
      (sourceFormRatio_coordinateFrame d p (normalCoreForm S p))

/-- The same normal chart restricted along the original surface core. -/
def normalCoreBase (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) :
    PuncturedSource d → Model 2 :=
  normalChartBase S s ∘ Completion.surfaceCore d

/-- The actual local curvature density evaluated on the genuine source frame. -/
def normalCoreChartDensity (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (p : PuncturedSource d) : ℝ :=
  localNormalCurvature (S.metricData.normalConnections s) (normalCoreBase S s p)
    (mvfderiv (𝓡∂ 2) (normalCoreBase S s) p (sourceCoordinateFrame d p 0))
    (mvfderiv (𝓡∂ 2) (normalCoreBase S s) p (sourceCoordinateFrame d p 1))

theorem normalCoreBase_smoothAt (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (p : PuncturedSource d)
    (hp : Completion.surfaceMap d (Completion.surfaceCore d p) ∈
      (S.metricData.normalCharts s).chart.target) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Model 2) ∞ (normalCoreBase S s) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  exact (normalChartBase_smoothAt S s (Completion.surfaceCore d p) hp).comp p
    (S.completion.surfaceCore_smooth p)

/-- Local normal-connection smoothness and the actual derivative chain rule
give local smoothness of the frame density. -/
theorem normalCoreChartDensity_smoothAt (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (p : PuncturedSource d)
    (hp : Completion.surfaceMap d (Completion.surfaceCore d p) ∈
      (S.metricData.normalCharts s).chart.target) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (normalCoreChartDensity S s) p := by
  have hx := normalCoreBase_smoothAt S s p hp
  have hv (i : Fin 2) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Model 2) ∞
      (fun q => mvfderiv (𝓡∂ 2) (normalCoreBase S s) q
        (sourceCoordinateFrame d q i)) p :=
    localDerivative_evaluation_smoothAt (𝓡∂ 2) (normalCoreBase S s)
      (sourceCoordinateField d (EuclideanSpace.basisFun (Fin 2) ℝ i)) p hx
      (sourceCoordinateField_smooth d (EuclideanSpace.basisFun (Fin 2) ℝ i) p)
  have ha : ContDiff ℝ ∞ (S.metricData.normalConnections s) := hS.metric.2.1.2.1 s
  have hd := (ha.fderiv_right (m := ∞) (by simp)).contMDiff.contMDiffAt.comp p hx
  change ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
    (fun q => (fderiv ℝ (S.metricData.normalConnections s) (normalCoreBase S s q)
      (mvfderiv (𝓡∂ 2) (normalCoreBase S s) q (sourceCoordinateFrame d q 0)))
      (mvfderiv (𝓡∂ 2) (normalCoreBase S s) q (sourceCoordinateFrame d q 1)) -
      (fderiv ℝ (S.metricData.normalConnections s) (normalCoreBase S s q)
      (mvfderiv (𝓡∂ 2) (normalCoreBase S s) q (sourceCoordinateFrame d q 1)))
      (mvfderiv (𝓡∂ 2) (normalCoreBase S s) q (sourceCoordinateFrame d q 0))) p
  exact ((hd.clm_apply (hv 0)).clm_apply (hv 1)).sub
    ((hd.clm_apply (hv 1)).clm_apply (hv 0))

theorem normalCoreFrameDensity_eq_chart (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S)
    (s : Completion.Surface d) (p : PuncturedSource d)
    (hp : Completion.surfaceMap d (Completion.surfaceCore d p) ∈
      (S.metricData.normalCharts s).chart.target) :
    normalCoreFrameDensity S p = normalCoreChartDensity S s p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  have hc (i : Fin 2) :
      mvfderiv (𝓡∂ 2) (normalCoreBase S s) p (sourceCoordinateFrame d p i) =
        mfderiv (𝓡 2) 𝓘(ℝ, Model 2) (normalChartBase S s) (Completion.surfaceCore d p)
          (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
            (sourceCoordinateFrame d p i)) := by
    exact mfderiv_comp_apply p
      ((normalChartBase_smoothAt S s (Completion.surfaceCore d p) hp).mdifferentiableAt (by simp))
      ((S.completion.surfaceCore_smooth p).mdifferentiableAt (by simp))
      (sourceCoordinateFrame d p i)
  unfold normalCoreFrameDensity
  rw [normalCoreForm_apply]
  have hrep := actualNormalCurvature_represents S hS hP s (Completion.surfaceCore d p) hp
  dsimp only at hrep
  rw [hrep]
  change _ = localNormalCurvature (S.metricData.normalConnections s) (normalCoreBase S s p)
    (mvfderiv (𝓡∂ 2) (normalCoreBase S s) p (sourceCoordinateFrame d p 0))
    (mvfderiv (𝓡∂ 2) (normalCoreBase S s) p (sourceCoordinateFrame d p 1))
  rw [hc 0, hc 1]
  rfl

theorem normalCoreFrameDensity_smooth (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (normalCoreFrameDensity S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro p
  let s := Completion.surfaceCore d p
  have hp : Completion.surfaceMap d (Completion.surfaceCore d p) ∈
      (S.metricData.normalCharts s).chart.target := hS.metric.2.1.1 s
  have hn : ∀ᶠ q in 𝓝 p, Completion.surfaceMap d (Completion.surfaceCore d q) ∈
      (S.metricData.normalCharts s).chart.target :=
    (S.completion.surfaceEmbedding.isEmbedding.continuous.comp
      S.completion.surfaceCore_smooth.continuous).continuousAt.preimage_mem_nhds
        ((S.metricData.normalCharts s).chart.open_target.mem_nhds hp)
  apply (normalCoreChartDensity_smoothAt S hS s p hp).congr_of_eventuallyEq
  exact hn.mono (fun q hq => normalCoreFrameDensity_eq_chart S hS hP s q hq)

theorem actualNormalCurvature_core_continuous (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    Continuous (surfaceCoreDensity S.completion (actualNormalCurvature S)) := by
  have he : surfaceCoreDensity S.completion (actualNormalCurvature S) =
      normalCoreFrameDensity S := funext (surfaceCoreDensity_eq_frame S)
  rw [he]
  exact (normalCoreFrameDensity_smooth S hS hP).continuous

/-- The finite proper-source core conjunct of the original SurfaceIntegrable.
No claim about the unbounded ends is included. -/
theorem actualNormalCurvature_core_integrable (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    Integrable (surfaceCoreDensity S.completion (actualNormalCurvature S))
      (properSourceAreaMeasure d) :=
  properSource_continuous_integrable d (actualNormalCurvature_core_continuous S hS hP)

/-- The exact remaining obligation is integrability on BOTH unbounded original
endRegion cylinders. The finite-core theorem does not discharge those ends. -/
theorem actualNormalCurvature_SurfaceIntegrable_iff_ends
    (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    SurfaceIntegrable S.completion (actualNormalCurvature S) ↔
      ∀ side, IntegrableOn
        (surfaceEndDensity S.completion (actualNormalCurvature S) side) endRegion := by
  constructor
  · exact fun h => h.2
  · intro hEnds
    exact ⟨actualNormalCurvature_core_integrable S hS hP, hEnds⟩

end KnotHolonomy.ContractRevision20261025.NativeNormalSurfaceCoreIntegrability
