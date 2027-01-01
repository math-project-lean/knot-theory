import P015ProductExtensions
import P015OutgoingBoundary
import P015BoundaryMetricAccess
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG08
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure

/-! Absolute product densities and exact original physical measure readback.
The physical statements retain the original measure, and restrict it to its
actual cap/retained piece. No finite physical measure is equated with a
whole infinite product cylinder. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure
open GG41Product
open KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure

abbrev BoundaryForm := BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ

/-- A measurable subset of an actual partial chart source has measurable image. -/
theorem measurableSet_partialChart_image {Y Z : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : OpenPartialHomeomorph Y Z) (A : Set Y)
    (hA : MeasurableSet A) (hsub : A ⊆ e.source) : MeasurableSet (e '' A) := by
  let H := e.toHomeomorphSourceTarget
  have hdom : MeasurableSet (Subtype.val ⁻¹' A : Set e.source) :=
    measurable_subtype_coe hA
  have hlocal : MeasurableSet (H '' (Subtype.val ⁻¹' A : Set e.source)) :=
    H.toMeasurableEquiv.measurableSet_image.mpr hdom
  have hglobal := (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr hlocal
  have heq : Subtype.val '' (H '' (Subtype.val ⁻¹' A : Set e.source)) = e '' A := by
    ext z
    constructor
    · rintro ⟨z',⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y.val,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨H ⟨y,hsub hy⟩,⟨⟨y,hsub hy⟩,hy,rfl⟩,rfl⟩
  rwa [heq] at hglobal

/-- The boundary density is calculated from the actual boundary bilinear form. -/
def boundaryDensity (g : BoundaryCoord → BoundaryForm) (u : BoundaryCoord) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt |(boundaryGram (g u)).det|)

theorem boundaryDensity_continuous (g : BoundaryCoord → BoundaryForm) (hg : Continuous g) :
    Continuous (boundaryDensity g) := by
  unfold boundaryDensity boundaryGram
  apply ENNReal.continuous_ofReal.comp
  fun_prop

theorem boundaryDensity_measurable (g : BoundaryCoord → BoundaryForm) (hg : Continuous g) :
    Measurable (boundaryDensity g) := (boundaryDensity_continuous g hg).measurable

def boundaryCoordinateMeasure (g : BoundaryCoord → BoundaryForm) : Measure BoundaryCoord :=
  volume.withDensity (boundaryDensity g)

/-- This is the Gram of the actual two-slot product tensor in its displayed basis. -/
def actualProductGram (g : BoundaryForm) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  fun i j => productForm g (basisVector i) (basisVector j)

theorem actualProductGram_eq (g : BoundaryForm) :
    actualProductGram g = productGram (boundaryGram g) := by
  ext i j
  exact (productGram_is_actual_form g i j).symm

theorem actualProductGram_density (g : BoundaryForm) :
    Real.sqrt |(actualProductGram g).det| = Real.sqrt |(boundaryGram g).det| := by
  rw [actualProductGram_eq]
  exact productGram_absolute_density (boundaryGram g)

/-- Absolute density, rather than only invariance under translation. -/
theorem boundaryCoordinateMeasure_prod (g : BoundaryCoord → BoundaryForm)
    (hg : Measurable (boundaryDensity g)) :
    (boundaryCoordinateMeasure g).prod (volume : Measure ℝ) =
      ((volume : Measure BoundaryCoord).prod (volume : Measure ℝ)).withDensity
        (fun p : Model => ENNReal.ofReal (Real.sqrt |(actualProductGram (g p.1)).det|)) := by
  have h := MeasureTheory.prod_withDensity_left (μ := (volume : Measure BoundaryCoord))
    (ν := (volume : Measure ℝ)) hg
  simpa only [boundaryCoordinateMeasure, boundaryDensity, actualProductGram_density] using h

/-- One original finite-cover normalization is transported through the product.
The upstairs measure receives no additional multiplicity factor. -/
theorem normalizedCoverMeasure_prod {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (n : ℕ) (π : Y → Z) (σ : Measure Y) [SFinite σ] (hπ : Measurable π) :
    (normalizedCoverMeasure n π σ).prod (volume : Measure ℝ) =
      normalizedCoverMeasure n (Prod.map π (id : ℝ → ℝ))
        (σ.prod (volume : Measure ℝ)) := by
  unfold normalizedCoverMeasure
  rw [Measure.prod_smul_left]
  congr 1
  simpa only [Measure.map_id] using
    (Measure.map_prod_map σ (volume : Measure ℝ) hπ measurable_id)

/-- The unchanged boundary measure times Lebesgue raw time is translation invariant. -/
theorem rawTranslate_measurePreserving {Y : Type*} [MeasurableSpace Y]
    (σ : Measure Y) [SFinite σ] (a : ℝ) :
    MeasurePreserving (rawTranslate a : Y × ℝ → Y × ℝ)
      (σ.prod (volume : Measure ℝ)) (σ.prod (volume : Measure ℝ)) := by
  exact (MeasurePreserving.id σ).prod (measurePreserving_add_right volume a)

theorem rawTranslate_map {Y : Type*} [MeasurableSpace Y]
    (σ : Measure Y) [SFinite σ] (a : ℝ) :
    Measure.map (rawTranslate a : Y × ℝ → Y × ℝ)
      (σ.prod (volume : Measure ℝ)) = σ.prod (volume : Measure ℝ) :=
  (rawTranslate_measurePreserving σ a).map_eq

/-- Restrictions are literal boundary/time windows of that same product measure. -/
theorem product_window {Y : Type*} [MeasurableSpace Y]
    (σ : Measure Y) [SFinite σ] (U : Set Y) (I : Set ℝ) :
    (σ.prod (volume : Measure ℝ)).restrict (U ×ˢ I) =
      (σ.restrict U).prod ((volume : Measure ℝ).restrict I) :=
  (Measure.prod_restrict U I).symm

open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapGluing001 SourceActualTwoCapMeasurePartition
open SourceActualIncomingUnknotCollar001 SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapDirectFiniteMeasure001 SourceActualTwoCapMeasureTransport001
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

open KnotHolonomy.Dots.SharedGeometry
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceActualTwoCapMetricMeasure013
open GG41Original

section OriginalOutgoingBoundaryDensity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Literal inverse of one original selected GC01 boundary chart, followed by
its inclusion into the same original filled cap. -/
def outgoingBoundaryParameter (i : OutgoingChartIndex x d n hn)
    (u : BoundaryCoord) : CapFilledCarrier x d n :=
  ((GC01.actualBoundaryPartialChart x d n hn i.val).symm u).val

def outgoingBoundaryParameterTangent (i : OutgoingChartIndex x d n hn)
    (u : BoundaryCoord) : BoundaryCoord →L[ℝ] E4 :=
  letI := capFilledChartedSpace x d n hn
  mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (modelWithCornersEuclideanHalfSpace 4)
    (outgoingBoundaryParameter x d n hn i) u

/-- The form has no independent metric input: it is the two-slot pullback of
the original physical tuple's literal cap tensor g. -/
def outgoingFixedBoundaryForm
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord) : BoundaryForm :=
  (g (outgoingBoundaryParameter x d n hn i u)).bilinearComp
    (outgoingBoundaryParameterTangent x d n hn i u)
    (outgoingBoundaryParameterTangent x d n hn i u)

@[simp] theorem outgoingFixedBoundaryForm_apply
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) (u v w : BoundaryCoord) :
    outgoingFixedBoundaryForm x d n hn g i u v w =
      g (outgoingBoundaryParameter x d n hn i u)
        (outgoingBoundaryParameterTangent x d n hn i u v)
        (outgoingBoundaryParameterTangent x d n hn i u w) := rfl

/-- Exact determinant density in the unchanged original finite boundary chart. -/
def outgoingFixedBoundaryDensity
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) : BoundaryCoord → ℝ≥0∞ :=
  boundaryDensity (outgoingFixedBoundaryForm x d n hn g i)

def outgoingFixedBoundaryCoordinateMeasure
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) : Measure BoundaryCoord :=
  (volume.withDensity (outgoingFixedBoundaryDensity x d n hn g i)).restrict
    (outgoingFixedBoundaryChart x d n hn i).target

/-- Readback through the transported GG25 chart is the literal original cap
parameter, including the divisor and all native sheets. -/
theorem outgoingBoundaryParameter_sameGG25
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord) :
    ((outgoingBoundaryHomeomorph x d n hn).symm
      ((outgoingFixedBoundaryChart x d n hn i).symm u)).val =
      outgoingBoundaryParameter x d n hn i u := by
  simp only [outgoingFixedBoundaryChart, outgoingBoundaryChart_symm_apply,
    Homeomorph.symm_apply_apply]
  rfl

theorem outgoingFixedBoundaryForm_symmetric
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hg : ∀ q v w, g q v w = g q w v)
    (i : OutgoingChartIndex x d n hn) (u v w : BoundaryCoord) :
    outgoingFixedBoundaryForm x d n hn g i u v w =
      outgoingFixedBoundaryForm x d n hn g i u w v := by
  exact hg _ _ _

theorem outgoingFixedBoundaryForm_positive
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hg : ∀ q v, v ≠ 0 → 0 < g q v v)
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord)
    (hD : Function.Injective (outgoingBoundaryParameterTangent x d n hn i u))
    (v : BoundaryCoord) (hv : v ≠ 0) :
    0 < outgoingFixedBoundaryForm x d n hn g i u v v := by
  have hDv : outgoingBoundaryParameterTangent x d n hn i u v ≠ 0 := by
    intro heq
    exact hv (hD (heq.trans (map_zero (outgoingBoundaryParameterTangent x d n hn i u)).symm))
  exact hg _ _ hDv

/-- Absolute full product Gram density is fixed by that same actual g. -/
theorem outgoingFixed_absoluteProductDensity
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) (p : Model) :
    ENNReal.ofReal (Real.sqrt
      |(actualProductGram (outgoingFixedBoundaryForm x d n hn g i p.1)).det|) =
      outgoingFixedBoundaryDensity x d n hn g i p.1 := by
  rw [actualProductGram_density]
  rfl

theorem outgoingFixed_absoluteProductMeasure
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn)
    (hg : Measurable (outgoingFixedBoundaryDensity x d n hn g i)) :
    (boundaryCoordinateMeasure (outgoingFixedBoundaryForm x d n hn g i)).prod
      (volume : Measure ℝ) =
      ((volume : Measure BoundaryCoord).prod (volume : Measure ℝ)).withDensity
        (fun p : Model => ENNReal.ofReal (Real.sqrt
          |(actualProductGram (outgoingFixedBoundaryForm x d n hn g i p.1)).det|)) :=
  boundaryCoordinateMeasure_prod (outgoingFixedBoundaryForm x d n hn g i) hg

theorem outgoingFixedBoundaryForm_positive_on_target
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hg : ∀ q v, v ≠ 0 → 0 < g q v v)
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord)
    (hu : u ∈ (outgoingFixedBoundaryChart x d n hn i).target)
    (v : BoundaryCoord) (hv : v ≠ 0) :
    0 < outgoingFixedBoundaryForm x d n hn g i u v v := by
  apply outgoingFixedBoundaryForm_positive x d n hn g hg i u
  · exact originalBoundary_parameter_tangent_injective x d n hn i.val u
      (by simpa only [outgoingFixedBoundaryChart, outgoingBoundaryChart_target] using hu)
  · exact hv

end OriginalOutgoingBoundaryDensity

section GlobalOriginalBoundaryMeasure
open GC01
open SourceCapFilledSmoothManifold SourceChartMetricDensity SourceCornerChartMeasure
open SourceGlobalChartDensityMeasure SourceGlobalChartDensityFinite

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local instance : ChartedSpace BoundaryCoord (actualBoundary x d n hn) :=
  actualBoundaryChartedSpace x d n hn
local instance : IsManifold (modelWithCornersSelf ℝ BoundaryCoord) ∞ (actualBoundary x d n hn) :=
  actualBoundary_smoothAtlas x d n hn
local instance : MeasurableSpace (actualBoundary x d n hn) := borel _
local instance : BorelSpace (actualBoundary x d n hn) := ⟨rfl⟩
local instance : T2Space (CapFilledCarrier x d n) :=
  SourceCapFilledHausdorff.capFilled_t2Space x d n
local instance : CompactSpace (actualBoundary x d n hn) :=
  isCompact_iff_compactSpace.mp (actualBoundary_compact x d n hn)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩

abbrev originalBoundaryBasis : Module.Basis (Fin 3) ℝ BoundaryCoord := Pi.basisFun ℝ (Fin 3)

variable
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hsym : ∀ z u v, g z u v = g z v u)
    (hpos : ∀ z u, u ≠ 0 → 0 < g z u u)
    (hsmooth : letI := capFilledChartedSpace x d n hn
      letI := capFilledIsManifold x d n hn
      ContMDiff (modelWithCornersEuclideanHalfSpace 4).tangent
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) =>
        g z.proj z.snd z.snd))

include hsym hpos hsmooth

/-- Smooth full Gram density of the metric induced from the same original cap g. -/
theorem originalBoundaryMetricDensity_continuous (p : actualBoundary x d n hn) :
    ContinuousOn
      (chartMetricDensity (modelWithCornersSelf ℝ BoundaryCoord) originalBoundaryBasis
        (originalBoundaryMetric x d n hn g) p)
      (chartAt BoundaryCoord p).target := by
  exact (chartMetricDensity_smooth (modelWithCornersSelf ℝ BoundaryCoord)
    originalBoundaryBasis (originalBoundaryMetric x d n hn g)
    (originalBoundaryMetric_symmetric x d n hn g hsym)
    (originalBoundaryMetric_positive x d n hn g hpos)
    (originalBoundaryMetric_quadratic_smooth x d n hn g hsmooth) p).continuousOn

/-- Existence and finiteness use the original compact all-point boundary and
its exact induced metric. The chart law fixes this measure uniquely. -/
theorem originalBoundaryMeasure_exists :
    ∃ σ : Measure (actualBoundary x d n hn),
      (∀ p : actualBoundary x d n hn,
        σ.restrict (chartAt BoundaryCoord p).source =
          cornerChartMeasure (modelWithCornersSelf ℝ BoundaryCoord) volume
            originalBoundaryBasis (originalBoundaryMetric x d n hn g) p) ∧
      IsFiniteMeasure σ := by
  have hd := originalBoundaryMetricDensity_continuous x d n hn g hsym hpos hsmooth
  obtain ⟨σ,hσ⟩ := exists_global_chart_density_measure (modelWithCornersSelf ℝ BoundaryCoord)
    volume originalBoundaryBasis (originalBoundaryMetric x d n hn g) hd
  exact ⟨σ,hσ,global_chart_density_isFinite (modelWithCornersSelf ℝ BoundaryCoord)
    volume originalBoundaryBasis (originalBoundaryMetric x d n hn g) hd σ hσ⟩

def originalBoundaryMeasure : Measure (actualBoundary x d n hn) :=
  Classical.choose (originalBoundaryMeasure_exists x d n hn g hsym hpos hsmooth)

theorem originalBoundaryMeasure_chart (p : actualBoundary x d n hn) :
    (originalBoundaryMeasure x d n hn g hsym hpos hsmooth).restrict
      (chartAt BoundaryCoord p).source =
      cornerChartMeasure (modelWithCornersSelf ℝ BoundaryCoord) volume
        originalBoundaryBasis (originalBoundaryMetric x d n hn g) p :=
  (Classical.choose_spec (originalBoundaryMeasure_exists x d n hn g hsym hpos hsmooth)).1 p

theorem originalBoundaryMeasure_finite :
    IsFiniteMeasure (originalBoundaryMeasure x d n hn g hsym hpos hsmooth) :=
  (Classical.choose_spec (originalBoundaryMeasure_exists x d n hn g hsym hpos hsmooth)).2

theorem originalBoundaryMeasure_unique
    (τ : Measure (actualBoundary x d n hn))
    (hτ : ∀ p : actualBoundary x d n hn,
      τ.restrict (chartAt BoundaryCoord p).source =
        cornerChartMeasure (modelWithCornersSelf ℝ BoundaryCoord) volume
          originalBoundaryBasis (originalBoundaryMetric x d n hn g) p) :
    τ = originalBoundaryMeasure x d n hn g hsym hpos hsmooth :=
  global_chart_density_unique (modelWithCornersSelf ℝ BoundaryCoord) volume
    originalBoundaryBasis (originalBoundaryMetric x d n hn g) τ
    (originalBoundaryMeasure x d n hn g hsym hpos hsmooth) hτ
    (originalBoundaryMeasure_chart x d n hn g hsym hpos hsmooth)

/-- The same native measure, transported to the literal original GG25 pullback
boundary through the proved whole-boundary homeomorphism. -/
def outgoingBoundaryMeasure : Measure (OutgoingBoundary x d n) :=
  Measure.map (outgoingBoundaryHomeomorph x d n hn)
    (originalBoundaryMeasure x d n hn g hsym hpos hsmooth)

theorem outgoingBoundaryMeasure_finite :
    IsFiniteMeasure (outgoingBoundaryMeasure x d n hn g hsym hpos hsmooth) := by
  letI := originalBoundaryMeasure_finite x d n hn g hsym hpos hsmooth
  unfold outgoingBoundaryMeasure
  infer_instance

theorem outgoingBoundaryMeasure_original_map :
    MeasurePreserving (outgoingBoundaryHomeomorph x d n hn)
      (originalBoundaryMeasure x d n hn g hsym hpos hsmooth)
      (outgoingBoundaryMeasure x d n hn g hsym hpos hsmooth) :=
  ⟨(outgoingBoundaryHomeomorph x d n hn).measurable, rfl⟩

theorem outgoingBoundaryMeasure_original_inverse :
    Measure.map (outgoingBoundaryHomeomorph x d n hn).symm
      (outgoingBoundaryMeasure x d n hn g hsym hpos hsmooth) =
      originalBoundaryMeasure x d n hn g hsym hpos hsmooth := by
  rw [outgoingBoundaryMeasure, Measure.map_map
    (outgoingBoundaryHomeomorph x d n hn).symm.measurable
    (outgoingBoundaryHomeomorph x d n hn).measurable]
  simp only [Function.comp_def, Homeomorph.symm_apply_apply]
  exact Measure.map_id

/-- Absolute original boundary measure on every measurable inverse-chart image. -/
theorem originalBoundaryMeasure_fixedChart_image
    (i : OutgoingChartIndex x d n hn) (Q : Set BoundaryCoord)
    (hQ : MeasurableSet Q)
    (hsub : Q ⊆ (outgoingFixedBoundaryChart x d n hn i).target)
    (himage : MeasurableSet ((actualBoundaryPartialChart x d n hn i.val).symm '' Q)) :
    originalBoundaryMeasure x d n hn g hsym hpos hsmooth
      ((actualBoundaryPartialChart x d n hn i.val).symm '' Q) =
      ∫⁻ u in Q, cornerChartDensity (modelWithCornersSelf ℝ BoundaryCoord)
        originalBoundaryBasis (originalBoundaryMetric x d n hn g) i.val u := by
  have hsub0 : Q ⊆ (actualBoundaryPartialChart x d n hn i.val).target := by
    simpa only [outgoingFixedBoundaryChart, outgoingBoundaryChart_target] using hsub
  have hsub' : Q ⊆ cornerChartTarget (modelWithCornersSelf ℝ BoundaryCoord) i.val := by
    simpa [cornerChartTarget] using
      (show Q ⊆ (chartAt BoundaryCoord i.val).target from hsub0)
  have hp : cornerChartPoint (modelWithCornersSelf ℝ BoundaryCoord) i.val =
      (actualBoundaryPartialChart x d n hn i.val).symm := rfl
  have h := SourceCornerChartImageMeasure.metricMeasure_chart_image
    (modelWithCornersSelf ℝ BoundaryCoord) volume originalBoundaryBasis
    (originalBoundaryMetric x d n hn g)
    (originalBoundaryMeasure x d n hn g hsym hpos hsmooth) i.val
    (originalBoundaryMeasure_chart x d n hn g hsym hpos hsmooth i.val)
    Q hQ hsub' (by simpa only [hp] using himage)
  simpa only [hp] using h

/-- The identical density is read on the literal GG25 chart image through the
proved whole-boundary homeomorphism, with no degree renormalization upstairs. -/
theorem outgoingBoundaryMeasure_fixedChart_image
    (i : OutgoingChartIndex x d n hn) (Q : Set BoundaryCoord)
    (hQ : MeasurableSet Q)
    (hsub : Q ⊆ (outgoingFixedBoundaryChart x d n hn i).target)
    (himage : MeasurableSet ((actualBoundaryPartialChart x d n hn i.val).symm '' Q)) :
    outgoingBoundaryMeasure x d n hn g hsym hpos hsmooth
      ((outgoingFixedBoundaryChart x d n hn i).symm '' Q) =
      ∫⁻ u in Q, cornerChartDensity (modelWithCornersSelf ℝ BoundaryCoord)
        originalBoundaryBasis (originalBoundaryMetric x d n hn g) i.val u := by
  let H := outgoingBoundaryHomeomorph x d n hn
  let e := actualBoundaryPartialChart x d n hn i.val
  have himg : (outgoingFixedBoundaryChart x d n hn i).symm '' Q =
      H.symm ⁻¹' (e.symm '' Q) := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,by simp only [H, e, outgoingFixedBoundaryChart,
        outgoingBoundaryChart_symm_apply, Homeomorph.symm_apply_apply]⟩
    · rintro ⟨u,hu,heq⟩
      refine ⟨u,hu,?_⟩
      apply H.symm.injective
      simpa only [H, e, outgoingFixedBoundaryChart, outgoingBoundaryChart_symm_apply,
        Homeomorph.symm_apply_apply] using heq
  rw [himg, outgoingBoundaryMeasure,
    Measure.map_apply H.measurable (H.symm.measurable himage)]
  have hpre : H ⁻¹' (H.symm ⁻¹' (e.symm '' Q)) = e.symm '' Q := by
    ext y
    simp only [mem_preimage,Homeomorph.symm_apply_apply]
  change originalBoundaryMeasure x d n hn g hsym hpos hsmooth
    (H ⁻¹' (H.symm ⁻¹' (e.symm '' Q))) = _
  rw [hpre]
  exact originalBoundaryMeasure_fixedChart_image x d n hn g hsym hpos hsmooth i Q hQ hsub himage

omit hsym hpos hsmooth in
/-- Coordinate covariance is obtained by the actual derivative chain from the
original boundary immersion and the original inverse chart. -/
theorem originalBoundaryMetric_chartTensor
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord)
    (hu : u ∈ (outgoingFixedBoundaryChart x d n hn i).target) :
    metricChartTensor (modelWithCornersSelf ℝ BoundaryCoord)
      (originalBoundaryMetric x d n hn g) i.val u =
      outgoingFixedBoundaryForm x d n hn g i u := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let J := modelWithCornersSelf ℝ BoundaryCoord
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := actualBoundaryPartialChart x d n hn i.val
  have hu' : u ∈ e.target := by
    simpa only [outgoingFixedBoundaryChart, outgoingBoundaryChart_target] using hu
  have he : e.MDifferentiable J J := mdifferentiable_chart (I := J) i.val
  have hi := ((actualBoundary_inclusion_smooth x d n hn) (e.symm u)).mdifferentiableAt (by simp)
  have hb := he.symm.mdifferentiableAt hu'
  have hD : outgoingBoundaryParameterTangent x d n hn i u =
      (mfderiv J I (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n)
        (e.symm u)).comp (mfderiv J J e.symm u) := by
    exact mfderiv_comp u hi hb
  ext v w
  change g ((e.symm u).val)
      (mfderiv J I (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n)
        (e.symm u) (mfderiv J J e.symm u v))
      (mfderiv J I (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n)
        (e.symm u) (mfderiv J J e.symm u w)) =
    g ((e.symm u).val)
      (outgoingBoundaryParameterTangent x d n hn i u v)
      (outgoingBoundaryParameterTangent x d n hn i u w)
  rw [hD]
  rfl

omit hsmooth in
/-- The original global-measure chart density equals the explicit Gram of the
literal finite-chart inverse in both tangent slots. -/
theorem outgoingFixedBoundaryDensity_is_original
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord)
    (hu : u ∈ (outgoingFixedBoundaryChart x d n hn i).target) :
    cornerChartDensity (modelWithCornersSelf ℝ BoundaryCoord)
      originalBoundaryBasis (originalBoundaryMetric x d n hn g) i.val u =
      outgoingFixedBoundaryDensity x d n hn g i u := by
  let A := outgoingFixedBoundaryForm x d n hn g i u
  have hGram : SourcePositiveMetricGram.metricGram originalBoundaryBasis A = boundaryGram A := by
    ext j k
    simp only [SourcePositiveMetricGram.metricGram, originalBoundaryBasis,
      boundaryGram, Pi.basisFun_apply]
  have hdet : 0 < (boundaryGram A).det := by
    rw [← hGram]
    exact SourcePositiveMetricGram.metricGram_det_pos originalBoundaryBasis A
      (outgoingFixedBoundaryForm_symmetric x d n hn g hsym i u)
      (outgoingFixedBoundaryForm_positive_on_target x d n hn g hpos i u hu)
  change ENNReal.ofReal (SourcePositiveMetricGram.metricDensity originalBoundaryBasis
    (metricChartTensor (modelWithCornersSelf ℝ BoundaryCoord)
      (originalBoundaryMetric x d n hn g) i.val u)) = _
  rw [originalBoundaryMetric_chartTensor x d n hn g i u hu]
  change ENNReal.ofReal (Real.sqrt (SourcePositiveMetricGram.metricGram originalBoundaryBasis A).det) =
    ENNReal.ofReal (Real.sqrt |(boundaryGram A).det|)
  rw [hGram, abs_of_pos hdet]

/-- Absolute measure in the fixed original finite chart, on the literal GG25
boundary, now expressed by the displayed actual Gram density. -/
theorem outgoingBoundaryMeasure_fixedChart_gram
    (i : OutgoingChartIndex x d n hn) (Q : Set BoundaryCoord)
    (hQ : MeasurableSet Q)
    (hsub : Q ⊆ (outgoingFixedBoundaryChart x d n hn i).target)
    (himage : MeasurableSet ((actualBoundaryPartialChart x d n hn i.val).symm '' Q)) :
    outgoingBoundaryMeasure x d n hn g hsym hpos hsmooth
      ((outgoingFixedBoundaryChart x d n hn i).symm '' Q) =
      ∫⁻ u in Q, outgoingFixedBoundaryDensity x d n hn g i u := by
  rw [outgoingBoundaryMeasure_fixedChart_image x d n hn g hsym hpos hsmooth i Q hQ hsub himage]
  apply setLIntegral_congr_fun hQ
  intro u hu
  exact outgoingFixedBoundaryDensity_is_original x d n hn g hsym hpos i u (hsub hu)

def outgoingCylinderMeasure : Measure (OutgoingBoundary x d n × ℝ) :=
  (outgoingBoundaryMeasure x d n hn g hsym hpos hsmooth).prod volume

theorem outgoingCylinderMeasure_rawTranslate (a : ℝ) :
    MeasurePreserving (rawTranslate a : OutgoingBoundary x d n × ℝ → OutgoingBoundary x d n × ℝ)
      (outgoingCylinderMeasure x d n hn g hsym hpos hsmooth)
      (outgoingCylinderMeasure x d n hn g hsym hpos hsmooth) := by
  letI := outgoingBoundaryMeasure_finite x d n hn g hsym hpos hsmooth
  exact rawTranslate_measurePreserving _ a

theorem outgoingCylinderMeasure_fixedChart_rectangle
    (i : OutgoingChartIndex x d n hn) (Q : Set BoundaryCoord) (I : Set ℝ)
    (hQ : MeasurableSet Q)
    (hsub : Q ⊆ (outgoingFixedBoundaryChart x d n hn i).target)
    (himage : MeasurableSet ((actualBoundaryPartialChart x d n hn i.val).symm '' Q)) :
    outgoingCylinderMeasure x d n hn g hsym hpos hsmooth
      (((outgoingFixedBoundaryChart x d n hn i).symm '' Q) ×ˢ I) =
      (∫⁻ u in Q, outgoingFixedBoundaryDensity x d n hn g i u) * volume I := by
  rw [outgoingCylinderMeasure, Measure.prod_prod,
    outgoingBoundaryMeasure_fixedChart_gram x d n hn g hsym hpos hsmooth i Q hQ hsub himage]

/-- All measurable subsets of the full original chart target are accepted;
image measurability is proved from that actual chart. -/
theorem outgoingBoundaryMeasure_fixedChart_gram_all
    (i : OutgoingChartIndex x d n hn) (Q : Set BoundaryCoord)
    (hQ : MeasurableSet Q)
    (hsub : Q ⊆ (outgoingFixedBoundaryChart x d n hn i).target) :
    outgoingBoundaryMeasure x d n hn g hsym hpos hsmooth
      ((outgoingFixedBoundaryChart x d n hn i).symm '' Q) =
      ∫⁻ u in Q, outgoingFixedBoundaryDensity x d n hn g i u := by
  apply outgoingBoundaryMeasure_fixedChart_gram x d n hn g hsym hpos hsmooth i Q hQ hsub
  apply measurableSet_partialChart_image _ Q hQ
  simpa only [OpenPartialHomeomorph.symm_source, outgoingFixedBoundaryChart,
    outgoingBoundaryChart_target] using hsub

theorem outgoingCylinderMeasure_fixedChart_rectangle_all
    (i : OutgoingChartIndex x d n hn) (Q : Set BoundaryCoord) (I : Set ℝ)
    (hQ : MeasurableSet Q)
    (hsub : Q ⊆ (outgoingFixedBoundaryChart x d n hn i).target) :
    outgoingCylinderMeasure x d n hn g hsym hpos hsmooth
      (((outgoingFixedBoundaryChart x d n hn i).symm '' Q) ×ˢ I) =
      (∫⁻ u in Q, outgoingFixedBoundaryDensity x d n hn g i u) * volume I := by
  rw [outgoingCylinderMeasure, Measure.prod_prod,
    outgoingBoundaryMeasure_fixedChart_gram_all x d n hn g hsym hpos hsmooth i Q hQ hsub]

end GlobalOriginalBoundaryMeasure

/-- Original coordinate splitting, with the established normalized Lebesgue measure. -/
abbrev originalProductCoordinates : E4 ≃L[ℝ] Model :=
  KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateSplit.nativeEndCoordinateSplit

theorem originalProductCoordinates_measurePreserving :
    MeasurePreserving originalProductCoordinates (volume : Measure E4)
      ((volume : Measure BoundaryCoord).prod (volume : Measure ℝ)) :=
  KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateSplit.nativeEndCoordinateSplit_measurePreserving

theorem originalProductCoordinates_symm_measurePreserving :
    MeasurePreserving originalProductCoordinates.symm
      ((volume : Measure BoundaryCoord).prod (volume : Measure ℝ)) (volume : Measure E4) :=
  KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateSplit.nativeEndCoordinateSplit_symm_measurePreserving

local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw d.disk n omega)

/-- The same original outgoing part of the same original glued measure. -/
theorem samePhysicalMeasure_outgoing
    (γ : ℝ) (νout : Measure ClosedBall4) (νin : Measure incomingCapBall)
    (μ : Measure (ActualTwoCapAttachment x d S.completion))
    (hμ : μ = actualDirectPhysicalMeasure x d S γ νout νin) :
    μ.restrict (actualMeasureOutgoing x d S.completion) =
      actualOutgoingMeasureOnX x d S.completion νout := by
  rw [hμ]
  exact actualDirectPhysicalMeasure_restrict_outgoing x d S γ νout νin

/-- The same original incoming part of the same original glued measure. -/
theorem samePhysicalMeasure_incoming
    (γ : ℝ) (νout : Measure ClosedBall4) (νin : Measure incomingCapBall)
    (μ : Measure (ActualTwoCapAttachment x d S.completion))
    (hμ : μ = actualDirectPhysicalMeasure x d S γ νout νin) :
    μ.restrict (actualMeasureIncoming x d S.completion) =
      actualIncomingMeasureOnX x d S.completion νin := by
  rw [hμ]
  exact actualDirectPhysicalMeasure_restrict_incoming x d S γ νout νin

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.actualProductGram_density
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.boundaryCoordinateMeasure_prod
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.normalizedCoverMeasure_prod
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.samePhysicalMeasure_outgoing
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.samePhysicalMeasure_incoming

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.originalBoundaryMeasure_exists
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.originalBoundaryMeasure_chart
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.outgoingBoundaryMeasure_original_inverse

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.outgoingBoundaryMeasure_fixedChart_gram
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.outgoingCylinderMeasure_fixedChart_rectangle

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.outgoingCylinderMeasure_fixedChart_rectangle_all
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41ProductMeasure.originalProductCoordinates_measurePreserving
