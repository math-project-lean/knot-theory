import ReferenceFields
import P044ProjectedEndIntegrability
import P044ReferenceAxis
import P044OriginalSurfaceHalfIntegral

/-! Original compensated-axis surface integrability. The core and BOTH
finite signed ends use their genuine Jacobians and source measures. The
omitted strict tails vanish for each actual late solution via PH04/PH05. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold Topology MeasureTheory
open scoped Topology Manifold ContDiff Bundle BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CompensatedSurface
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open ASDNormalConventions ASDCharacteristicNumbers EndpointIndexContracts
open KnotHolonomy.ContractRevision20261025.NativeNormalSurfaceCoreIntegrability
open KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureGluing
open P044Compensated P044ProjectedSurface P044ProjectedEnd P044ReferenceAxis
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d) := puncturedSource_chartedSpace d

theorem referenceAxis_core_density :
    monopoleDensity S.completion (referenceAxisCurvature S hS) = fun p =>
      (surfaceCoreDensity S.completion (physicalSurfaceProjectedCurvature S hS) p -
        omega * surfaceCoreDensity S.completion (actualNormalCurvature S) p) / Real.pi := by
  letI := S.completion.surfaceCharts
  funext p
  unfold monopoleDensity surfaceCoreDensity
  dsimp only
  rw [referenceAxisCurvature_apply]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,one_mul,zero_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem referenceAxis_end_density (side : Bool) :
    endMonopoleDensity S.completion (referenceAxisCurvature S hS) side = fun z =>
      (surfaceEndDensity S.completion (physicalSurfaceProjectedCurvature S hS) side z -
        omega * surfaceEndDensity S.completion (actualNormalCurvature S) side z) / Real.pi := by
  letI := S.completion.surfaceCharts
  funext z
  let p := surfaceEndParam d side z
  let v : Fin 2 → TangentSpace (𝓡 2) p := fun i =>
    mfderiv (𝓡 2) (𝓡 2) (surfaceEndParam d side) z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let sign : ℝ := if 0 < S.completion.surfaceOrientation.topForm p v then 1 else -1
  change sign * (referenceAxisCurvature S hS p v).im / Real.pi =
    (sign * physicalSurfaceProjectedCurvature S hS p v -
      omega * (sign * actualNormalCurvature S p v)) / Real.pi
  rw [referenceAxisCurvature_apply]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,one_mul,zero_add]
  ring

theorem referenceAxis_core_integrable (pos : PositiveNormalConvention S) :
    Integrable (monopoleDensity S.completion (referenceAxisCurvature S hS))
      (properSourceAreaMeasure d) := by
  rw [referenceAxis_core_density]
  exact ((physicalSurfaceProjectedCurvature_core_integrable S hS).sub
    ((actualNormalCurvature_core_integrable S hS pos).const_mul omega)).div_const Real.pi

theorem referenceAxis_finite_end_integrable (pos : PositiveNormalConvention S) (side : Bool) :
    IntegrableOn (endMonopoleDensity S.completion (referenceAxisCurvature S hS) side)
      (endRegion ∩ {z | z 1 ≤ 1}) volume := by
  rw [referenceAxis_end_density]
  exact ((physicalSurfaceProjectedCurvature_finite_end_integrable S hS side).sub
    ((actualNormalCurvature_finite_end_integrable S hS pos side).const_mul omega)).div_const Real.pi

theorem referenceAxis_end_tail_zero (hAb : AbelianBoundary S) (a : (Knot036.ReferenceFields.Solution S))
    (side : Bool) (z : Model 2) (hz : 1 < z 1) :
    endMonopoleDensity S.completion (referenceAxisCurvature S hS) side z = 0 := by
  letI := S.completion.surfaceCharts
  unfold endMonopoleDensity
  dsimp only
  rw [original_axis_surfaceEnd_zero S hS hAb a side z hz]
  simp

theorem referenceAxis_full_end_integrable (pos : PositiveNormalConvention S)
    (hAb : AbelianBoundary S) (a : (Knot036.ReferenceFields.Solution S)) (side : Bool) :
    IntegrableOn (endMonopoleDensity S.completion (referenceAxisCurvature S hS) side)
      endParameterRegion volume := by
  have hzero : IntegrableOn
      (endMonopoleDensity S.completion (referenceAxisCurvature S hS) side)
      (endRegion ∩ {z | 1 < z 1}) volume :=
    (integrableOn_zero : IntegrableOn (fun _ : Model 2 => (0 : ℝ)) _ volume).congr_fun
      (fun z hz => (referenceAxis_end_tail_zero S hS hAb a side z hz.2).symm)
      (endRegion_measurableSet.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).measurableSet)
  have he : endRegion = (endRegion ∩ {z | z 1 ≤ 1}) ∪ (endRegion ∩ {z | 1 < z 1}) := by
    ext z
    constructor
    · intro hz
      rcases le_or_gt (z 1) 1 with ht | ht
      · exact Or.inl ⟨hz,ht⟩
      · exact Or.inr ⟨hz,ht⟩
    · rintro (h|h) <;> exact h.1
  change IntegrableOn _ endRegion volume
  rw [he]
  exact (referenceAxis_finite_end_integrable S hS pos side).union hzero

theorem actual_original_end_param_smooth (side : Bool) :
    letI := S.completion.surfaceCharts; letI := S.completion.surfaceManifold;
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (surfaceEndParam d side) {z | 0 < z 1} := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro z hz
  have hwidth : 0 < globalCollarWidth d := (globalCollarWidth_properties d).1
  have hext := extendedSurfaceEndPoint_smoothAt S.completion side z (by
    dsimp at hz
    linarith : -globalCollarWidth d / 2 < z 1)
  have he := extendedSurfaceEndPoint_eventuallyEq_original (d := d) side z hz
  exact (hext.congr_of_eventuallyEq he.symm).contMDiffWithinAt

theorem each_original_reference_SurfaceIntegrability (pos : PositiveNormalConvention S)
    (hAb : AbelianBoundary S) (a : (Knot036.ReferenceFields.Solution S)) :
    SurfaceIntegrability S.completion (referenceAxisCurvature S hS) :=
  ⟨referenceAxis_core_integrable S hS pos, fun side =>
    ⟨actual_original_end_param_smooth S side,
      referenceAxis_full_end_integrable S hS pos hAb a side⟩⟩

theorem each_original_reference_CFormIntegrable (pos : PositiveNormalConvention S)
    (hAb : AbelianBoundary S) (a : (Knot036.ReferenceFields.Solution S)) :
    P044OriginalSurface.CFormIntegrable S.completion
      (fun p => -referenceAxisCurvature S hS p) :=
  P044OriginalSurface.originalCFormIntegrable_of_reference S.completion _
    (each_original_reference_SurfaceIntegrability S hS pos hAb a)
#print axioms each_original_reference_SurfaceIntegrability
#print axioms each_original_reference_CFormIntegrable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CompensatedSurface
