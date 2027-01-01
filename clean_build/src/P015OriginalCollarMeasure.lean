import P015OriginalProductMeasure
import P015IncomingProductMeasure
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41CollarMeasure

open KnotHolonomy.ContractRevision20261109
open SourceChartMetricDensity SourceCornerChartMeasure SourcePositiveMetricGram SourceMetricDensityPullback
open GG41ProductMeasure

section SelfModelParameters
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
  (g : M → E →L[ℝ] E →L[ℝ] ℝ)

/-- The metric of the actual parametrization, differentiating both tangent slots. -/
def actualParameterTensor (f : E → M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (g (f z)).bilinearComp
    (mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) f z : E →L[ℝ] E)
    (mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) f z : E →L[ℝ] E)

theorem actualParameterTensor_coordinate_pullback (p : M) (f : E → M) (z : E)
    (hf : ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞ f z)
    (hz : f z ∈ (chartAt E p).source) :
    actualParameterTensor g f z = metricLinearPullback
      (fderiv ℝ ((chartAt E p) ∘ f) z)
      (metricChartTensor (modelWithCornersSelf ℝ E) g p ((chartAt E p) (f z))) := by
  let I := modelWithCornersSelf ℝ E
  let e := chartAt E p
  let F : E → E := e ∘ f
  have he : e.MDifferentiable I I := mdifferentiable_chart (I := I) p
  have hF := (he.mdifferentiableAt hz).comp z (hf.mdifferentiableAt (by simp))
  have hFD : HasFDerivAt F (fderiv ℝ F z) z :=
    hF.differentiableAt.hasFDerivAt
  have hInv := (he.symm.mdifferentiableAt (e.map_source hz)).hasMFDerivAt
  have hcomp := hInv.comp z hFD.hasMFDerivAt
  have heq : e.symm ∘ F =ᶠ[𝓝 z] f := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)] with w hw
    exact e.left_inv hw
  have hD := (hcomp.congr_of_eventuallyEq heq.symm).mfderiv
  ext u v
  change g (f z)
    (mfderiv I I f z u) (mfderiv I I f z v) =
      g (e.symm (e (f z)))
        (mfderiv I I e.symm (e (f z)) (fderiv ℝ F z u))
        (mfderiv I I e.symm (e (f z)) (fderiv ℝ F z v))
  rw [hD]
  rw [e.left_inv hz]
  rfl

theorem actualParameterTensor_density (p : M) (f : E → M) (z : E)
    (hf : ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞ f z)
    (hz : f z ∈ (chartAt E p).source) :
    metricDensity b (actualParameterTensor g f z) =
      |(fderiv ℝ ((chartAt E p) ∘ f) z).det| *
        chartMetricDensity (modelWithCornersSelf ℝ E) b g p ((chartAt E p) (f z)) := by
  rw [actualParameterTensor_coordinate_pullback g p f z hf hz,metricDensity_linearPullback]
  have hd : (metricBasisMatrix b (fderiv ℝ ((chartAt E p) ∘ f) z)).det =
      (fderiv ℝ ((chartAt E p) ∘ f) z).det := by
    have hm : metricBasisMatrix b (fderiv ℝ ((chartAt E p) ∘ f) z) =
        LinearMap.toMatrix b b (fderiv ℝ ((chartAt E p) ∘ f) z).toLinearMap := by
      ext i j
      simp only [metricBasisMatrix,LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
    rw [hm]
    exact LinearMap.det_toMatrix b _
  rw [hd]
  rfl

/-- Original volume in an arbitrary genuine smooth injective parametrization.
The input volume law is the unchanged original chart law. -/
theorem actualMetricMeasure_parameter_image
    (σ : Measure M) (p : M)
    (hσ : σ.restrict (chartAt E p).source =
      cornerChartMeasure (modelWithCornersSelf ℝ E) m b g p)
    (f : E → M) (Q : Set E) (hQ : MeasurableSet Q)
    (hsource : ∀ z ∈ Q, f z ∈ (chartAt E p).source)
    (hinj : InjOn f Q)
    (hf : ∀ z ∈ Q,
      ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞ f z) :
    σ (f '' Q) = ∫⁻ z in Q, ENNReal.ofReal (metricDensity b (actualParameterTensor g f z)) ∂m := by
  let I := modelWithCornersSelf ℝ E
  let e := chartAt E p
  let F : E → E := e ∘ f
  have he : e.MDifferentiable I I := mdifferentiable_chart (I := I) p
  have hdiff (z : E) (hz : z ∈ Q) : HasFDerivWithinAt F (fderiv ℝ F z) Q z := by
    have hF := (he.mdifferentiableAt (hsource z hz)).comp z
      ((hf z hz).mdifferentiableAt (by simp))
    exact hF.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hFi : InjOn F Q := by
    intro u hu v hv huv
    exact hinj hu hv (e.injOn (hsource u hu) (hsource v hv) huv)
  have hFmeas : MeasurableSet (F '' Q) := measurable_image_of_fderivWithin hQ hdiff hFi
  have hFsub : F '' Q ⊆ e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_source (hsource z hz)
  have hImage : f '' Q = e.symm '' (F '' Q) := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨F z,⟨z,hz,rfl⟩,e.left_inv (hsource z hz)⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,(e.left_inv (hsource z hz)).symm⟩
  have hmeas : MeasurableSet (e.symm '' (F '' Q)) :=
    measurableSet_partialChart_image e.symm (F '' Q) hFmeas hFsub
  have hchart := SourceCornerChartImageMeasure.metricMeasure_chart_image I m b g σ p hσ
    (F '' Q) hFmeas (by simpa [cornerChartTarget,I] using hFsub)
    (by simpa [cornerChartPoint,I] using hmeas)
  rw [hImage]
  change σ (cornerChartPoint I p '' (F '' Q)) = _
  rw [hchart]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul m hQ hdiff hFi]
  apply setLIntegral_congr_fun hQ
  intro z hz
  change ENNReal.ofReal |(fderiv ℝ F z).det| *
    ENNReal.ofReal (chartMetricDensity I b g p (F z)) = _
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal (actualParameterTensor_density b g p f z (hf z hz) (hsource z hz)).symm

end SelfModelParameters


section CornerParameters
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
  (g : M → E →L[ℝ] E →L[ℝ] ℝ)

def actualCornerParameterTensor (f : E → M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (g (f z)).bilinearComp
    (mfderiv (modelWithCornersSelf ℝ E) I f z : E →L[ℝ] E)
    (mfderiv (modelWithCornersSelf ℝ E) I f z : E →L[ℝ] E)

theorem actualCornerParameterTensor_coordinate_pullback (p : M) (f : E → M) (z : E)
    (hf : ContMDiffAt (modelWithCornersSelf ℝ E) I ∞ f z)
    (hz : f z ∈ (chartAt H p).source)
    (hi : (extChartAt I p) (f z) ∈ interior (range I)) :
    actualCornerParameterTensor I g f z = metricLinearPullback
      (fderiv ℝ ((extChartAt I p) ∘ f) z)
      (metricChartTensor I g p (I.symm ((extChartAt I p) (f z)))) := by
  let J := modelWithCornersSelf ℝ E
  let e := extChartAt I p
  let F : E → E := e ∘ f
  have hF : ContMDiffAt J J ∞ F z := (contMDiffAt_extChartAt' hz).comp z hf
  have hFD : HasFDerivAt F (fderiv ℝ F z) z :=
    (hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hz' : f z ∈ e.source := by simpa only [e,extChartAt_source] using hz
  have ht : F z ∈ e.target := e.map_source hz'
  have hRange : range I ∈ 𝓝 (F z) :=
    mem_of_superset (isOpen_interior.mem_nhds hi) interior_subset
  have hInvC : ContMDiffAt J I ∞ e.symm (F z) :=
    (contMDiffWithinAt_extChartAt_symm_range p ht).contMDiffAt hRange
  have hcomp := (hInvC.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hFD.hasMFDerivAt
  have heq : e.symm ∘ F =ᶠ[𝓝 z] f := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I:=I) p).mem_nhds hz')] with w hw
    exact e.left_inv hw
  have hD := (hcomp.congr_of_eventuallyEq heq.symm).mfderiv
  have hct : F z ∈ cornerChartTarget I p := by
    exact ⟨(chartAt H p) (f z),(chartAt H p).map_source hz,rfl⟩
  have hDc := SourceCornerInteriorDerivative.cornerChartPoint_interior_derivative I p (F z) hct hi
  ext u v
  change g (f z) (mfderiv J I f z u) (mfderiv J I f z v) =
    g ((chartAt H p).symm (I.symm (F z)))
      (mfderiv I I (chartAt H p).symm (I.symm (F z)) (fderiv ℝ F z u))
      (mfderiv I I (chartAt H p).symm (I.symm (F z)) (fderiv ℝ F z v))
  rw [← hDc]
  change g (f z) (mfderiv J I f z u) (mfderiv J I f z v) =
    g (e.symm (F z))
      (mfderiv J I e.symm (F z) (fderiv ℝ F z u))
      (mfderiv J I e.symm (F z) (fderiv ℝ F z v))
  have hD' : (mfderiv J I f z : E →L[ℝ] E) =
      (mfderiv J I e.symm (F z) : E →L[ℝ] E).comp (fderiv ℝ F z) := hD
  change g (f z) ((mfderiv J I f z : E →L[ℝ] E) u) ((mfderiv J I f z : E →L[ℝ] E) v) =
    g (e.symm (F z))
      ((mfderiv J I e.symm (F z) : E →L[ℝ] E) (fderiv ℝ F z u))
      ((mfderiv J I e.symm (F z) : E →L[ℝ] E) (fderiv ℝ F z v))
  rw [hD']
  have hp : e.symm (F z) = f z := e.left_inv hz'
  rw [hp]
  rfl



theorem actualCornerParameterTensor_density (p : M) (f : E → M) (z : E)
    (hf : ContMDiffAt (modelWithCornersSelf ℝ E) I ∞ f z)
    (hz : f z ∈ (chartAt H p).source)
    (hi : (extChartAt I p) (f z) ∈ interior (range I)) :
    metricDensity b (actualCornerParameterTensor I g f z) =
      |(fderiv ℝ ((extChartAt I p) ∘ f) z).det| *
        chartMetricDensity I b g p (I.symm ((extChartAt I p) (f z))) := by
  rw [actualCornerParameterTensor_coordinate_pullback I g p f z hf hz hi,
    metricDensity_linearPullback]
  have hm : metricBasisMatrix b (fderiv ℝ ((extChartAt I p) ∘ f) z) =
      LinearMap.toMatrix b b (fderiv ℝ ((extChartAt I p) ∘ f) z).toLinearMap := by
    ext i j
    simp only [metricBasisMatrix,LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
  rw [hm,LinearMap.det_toMatrix]
  rfl

/-- The original corner-metric volume in an arbitrary actual interior parameter,
with all coordinate changes performed by its genuine manifold derivative. -/
theorem actualCornerMetricMeasure_parameter_image
    (m : Measure E) [m.IsAddHaarMeasure] (σ : Measure M) (p : M)
    (hσ : σ.restrict (chartAt H p).source = cornerChartMeasure I m b g p)
    (f : E → M) (Q : Set E) (hQ : MeasurableSet Q)
    (hsource : ∀ z ∈ Q, f z ∈ (SourceInteriorEuclideanCharts.euclideanChart I p).source)
    (hinj : InjOn f Q)
    (hf : ∀ z ∈ Q, ContMDiffAt (modelWithCornersSelf ℝ E) I ∞ f z) :
    σ (f '' Q) = ∫⁻ z in Q, ENNReal.ofReal (metricDensity b (actualCornerParameterTensor I g f z)) ∂m := by
  let J := modelWithCornersSelf ℝ E
  let e := SourceInteriorEuclideanCharts.euclideanChart I p
  let F : E → E := e ∘ f
  have hdiff (z : E) (hz : z ∈ Q) : HasFDerivWithinAt F (fderiv ℝ F z) Q z := by
    have he : ContMDiffAt I J ∞ e (f z) :=
      (SourceInteriorEuclideanCharts.euclideanChart_smooth I p).contMDiffAt
        (e.open_source.mem_nhds (hsource z hz))
    exact (((he.comp z (hf z hz)).contDiffAt.differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
  have hFi : InjOn F Q := by
    intro u hu v hv huv
    exact hinj hu hv (e.injOn (hsource u hu) (hsource v hv) huv)
  have hFmeas : MeasurableSet (F '' Q) := measurable_image_of_fderivWithin hQ hdiff hFi
  have hFsub : F '' Q ⊆ e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_source (hsource z hz)
  have hImage : f '' Q = e.symm '' (F '' Q) := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨F z,⟨z,hz,rfl⟩,e.left_inv (hsource z hz)⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,(e.left_inv (hsource z hz)).symm⟩
  have heinv : (e.symm : E → M) = cornerChartPoint I p := by
    funext w
    exact SourceInteriorEuclideanCharts.euclideanChart_inverse I p w
  have hmeas : MeasurableSet (e.symm '' (F '' Q)) :=
    KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.measurableSet_partialChart_image
      e.symm (F '' Q) hFmeas hFsub
  have hFsubc : F '' Q ⊆ cornerChartTarget I p :=
    hFsub.trans (SourceCornerChartBorelSet.euclideanChart_target_subset_cornerChartTarget I p)
  have hchart := SourceCornerChartImageMeasure.metricMeasure_chart_image I m b g σ p hσ
    (F '' Q) hFmeas hFsubc (by simpa only [heinv] using hmeas)
  rw [hImage,heinv,hchart]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul m hQ hdiff hFi]
  apply setLIntegral_congr_fun hQ
  intro z hz
  have hsource' := hsource z hz
  rw [SourceInteriorEuclideanCharts.euclideanChart_source] at hsource'
  change ENNReal.ofReal |(fderiv ℝ F z).det| *
    ENNReal.ofReal (chartMetricDensity I b g p (I.symm (F z))) = _
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal
    (actualCornerParameterTensor_density I b g p f z (hf z hz) hsource'.1 hsource'.2).symm

#print axioms actualCornerMetricMeasure_parameter_image

end CornerParameters

section ProductCoordinateDensity
open KnotHolonomy.Dots.SharedGeometry GG41Product
open KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateSplit
def e4ProductForm (g : BoundaryForm) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (productForm g).bilinearComp originalProductCoordinates.toContinuousLinearMap
    originalProductCoordinates.toContinuousLinearMap

theorem originalProductCoordinates_basis (i : Fin 3 ⊕ Fin 1) :
    originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ (finSumFinEquiv i)) =
      basisVector i := by
  rcases i with i|i
  · change nativeEndCoordinateSplit (EuclideanSpace.basisFun (Fin 4) ℝ i.castSucc) = (Pi.single i 1,0)
    exact nativeEndCoordinateSplit_basis_spatial i
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change nativeEndCoordinateSplit (EuclideanSpace.basisFun (Fin 4) ℝ 3) = (0,1)
    exact nativeEndCoordinateSplit_basis_time

theorem e4ProductGram_reindex (g : BoundaryForm) :
    (metricGram (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (e4ProductForm g)).submatrix
        finSumFinEquiv finSumFinEquiv = productGram (boundaryGram g) := by
  ext i j
  change productForm g
    (originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ (finSumFinEquiv i)))
    (originalProductCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ (finSumFinEquiv j))) = _
  rw [originalProductCoordinates_basis,originalProductCoordinates_basis,productGram_is_actual_form]


theorem e4ProductForm_gram_det (g : BoundaryForm) :
    (metricGram (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (e4ProductForm g)).det =
      (boundaryGram g).det := by
  have h := congrArg (fun A : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ => A.det)
    (e4ProductGram_reindex g)
  rw [Matrix.det_submatrix_equiv_self,productGram_det] at h
  exact h

theorem e4ProductForm_density (g : BoundaryForm) :
    metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (e4ProductForm g) =
      Real.sqrt (boundaryGram g).det := by
  unfold metricDensity
  rw [e4ProductForm_gram_det]

theorem e4ProductForm_absolute_density (g : BoundaryForm) :
    Real.sqrt |(metricGram (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (e4ProductForm g)).det| =
      Real.sqrt |(boundaryGram g).det| := by
  rw [e4ProductForm_gram_det]
end ProductCoordinateDensity

section ActualIncomingVolume
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallDensity001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingPhysicalMeasure001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0<n)

include hS in
/-- The unchanged original incoming metric volume obeys the actual parameter
Gram law on every smooth injective coordinate patch, including the native axis. -/
theorem incomingActualMetricVolume_parameter_image
    (f : E4 → incomingCapBall) (Q : Set E4) (hQ : MeasurableSet Q)
    (hinj : InjOn f Q)
    (hf : ∀ z ∈ Q, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z) :
    incomingActualMetricVolume x d S hn (f '' Q) =
      ∫⁻ z in Q, ENNReal.ofReal (metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (actualParameterTensor (incomingGlobalTensor x d S hn) f z)) := by
  apply actualMetricMeasure_parameter_image volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (incomingGlobalTensor x d S hn) (incomingActualMetricVolume x d S hn) incomingBallCenter
  · exact incomingBallMetricVolume_chart_of_positive_smooth
      (incomingGlobalTensor x d S hn)
      (incomingGlobalTensor_symmetric x d S hn)
      (incomingGlobalTensor_positive x d S hn)
      (incomingGlobalTensor_quadratic_smooth x d S hS hn) incomingBallCenter
  · exact hQ
  · intro z hz
    rw [incomingBall_chart_source]
    trivial
  · exact hinj
  · exact hf


open GG41IncomingMeasure SourceFiniteCoverQuotientMeasure SourceActualIncomingBallNative001
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

/-- Downstairs boundary volume has precisely the original degree normalization. -/
def incomingPhysicalBoundaryMeasure : Measure UnitS3 :=
  normalizedCoverMeasure n (incomingNativeSphereMap n) (incomingBoundaryMeasure x d S hS hn)

theorem incomingPhysicalCylinderMeasure_normalized :
    (incomingPhysicalBoundaryMeasure x d S hS hn).prod volume =
      normalizedCoverMeasure n (Prod.map (incomingNativeSphereMap n) id)
        (incomingCylinderMeasure x d S hS hn) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  exact normalizedCoverMeasure_prod n (incomingNativeSphereMap n)
    (incomingBoundaryMeasure x d S hS hn) (incomingNativeSphereMap n).continuous.measurable

end ActualIncomingVolume

#print axioms actualCornerMetricMeasure_parameter_image
#print axioms e4ProductForm_gram_det
#print axioms actualMetricMeasure_parameter_image
#print axioms incomingActualMetricVolume_parameter_image

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41CollarMeasure
