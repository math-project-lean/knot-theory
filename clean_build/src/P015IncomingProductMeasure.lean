import P015OriginalProductMeasure
import P015IncomingBoundaryMetricRegularity
import P015IncomingBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41IncomingMeasure

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceChartMetricDensity SourceCornerChartMeasure
open SourceGlobalChartDensityMeasure SourceGlobalChartDensityFinite
open GG41 GG41Original GG41Product GG41ProductMeasure

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

abbrev NativeBoundaryCoord := EuclideanSpace ℝ (Fin 3)
abbrev nativeBoundaryBasis : Module.Basis (Fin 3) ℝ NativeBoundaryCoord :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0 < n)

include hS in
/-- Full-chart density of the original native incoming tensor selected at the
literal original reference slice. No new metric is chosen. -/
theorem incomingBoundaryMetricDensity_continuous (p : UnitS3) :
    ContinuousOn
      (chartMetricDensity (𝓡 3) nativeBoundaryBasis (incomingNativeBoundaryTensor x d S hn) p)
      (chartAt NativeBoundaryCoord p).target := by
  exact (chartMetricDensity_smooth (𝓡 3) nativeBoundaryBasis
    (incomingNativeBoundaryTensor x d S hn)
    (incomingNativeBoundaryTensor_symmetric x d S hn)
    (incomingNativeBoundaryTensor_positive x d S hn)
    (incomingNativeBoundaryTensor_quadratic_smooth x d S hn hS) p).continuousOn

include hS in
theorem incomingBoundaryMeasure_exists :
    ∃ σ : Measure UnitS3,
      (∀ p : UnitS3,
        σ.restrict (chartAt NativeBoundaryCoord p).source =
          cornerChartMeasure (𝓡 3) volume nativeBoundaryBasis
            (incomingNativeBoundaryTensor x d S hn) p) ∧
      IsFiniteMeasure σ := by
  have hd := incomingBoundaryMetricDensity_continuous x d S hS hn
  obtain ⟨σ,hσ⟩ := exists_global_chart_density_measure (𝓡 3) volume nativeBoundaryBasis
    (incomingNativeBoundaryTensor x d S hn) hd
  exact ⟨σ,hσ,global_chart_density_isFinite (𝓡 3) volume nativeBoundaryBasis
    (incomingNativeBoundaryTensor x d S hn) hd σ hσ⟩

/-- Canonical native upstairs boundary volume, fixed by the original full metric. -/
def incomingBoundaryMeasure : Measure UnitS3 :=
  Classical.choose (incomingBoundaryMeasure_exists x d S hS hn)

theorem incomingBoundaryMeasure_chart (p : UnitS3) :
    (incomingBoundaryMeasure x d S hS hn).restrict (chartAt NativeBoundaryCoord p).source =
      cornerChartMeasure (𝓡 3) volume nativeBoundaryBasis
        (incomingNativeBoundaryTensor x d S hn) p :=
  (Classical.choose_spec (incomingBoundaryMeasure_exists x d S hS hn)).1 p

theorem incomingBoundaryMeasure_finite : IsFiniteMeasure (incomingBoundaryMeasure x d S hS hn) :=
  (Classical.choose_spec (incomingBoundaryMeasure_exists x d S hS hn)).2

theorem incomingBoundaryMeasure_unique (τ : Measure UnitS3)
    (hτ : ∀ p : UnitS3,
      τ.restrict (chartAt NativeBoundaryCoord p).source =
        cornerChartMeasure (𝓡 3) volume nativeBoundaryBasis
          (incomingNativeBoundaryTensor x d S hn) p) :
    τ = incomingBoundaryMeasure x d S hS hn :=
  global_chart_density_unique (𝓡 3) volume nativeBoundaryBasis
    (incomingNativeBoundaryTensor x d S hn) τ (incomingBoundaryMeasure x d S hS hn)
    hτ (incomingBoundaryMeasure_chart x d S hS hn)

def incomingCylinderMeasure : Measure (UnitS3 × ℝ) :=
  (incomingBoundaryMeasure x d S hS hn).prod volume

theorem incomingCylinderMeasure_rawTranslate (a : ℝ) :
    MeasurePreserving (rawTranslate a : UnitS3 × ℝ → UnitS3 × ℝ)
      (incomingCylinderMeasure x d S hS hn) (incomingCylinderMeasure x d S hS hn) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  exact rawTranslate_measurePreserving _ a

/-- The actual inverse of the original fixed native sphere chart, including its
coordinate-norm equivalence, is differentiated on both slots. -/
def incomingFixedBoundaryTangent (i : IncomingChartIndex) (u : BoundaryCoord) :
    BoundaryCoord →L[ℝ] NativeBoundaryCoord :=
  mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3)
    (incomingFixedBoundaryChart i).symm u

def incomingFixedBoundaryForm (i : IncomingChartIndex) (u : BoundaryCoord) : BoundaryForm :=
  (incomingNativeBoundaryTensor x d S hn ((incomingFixedBoundaryChart i).symm u)).bilinearComp
    (incomingFixedBoundaryTangent i u) (incomingFixedBoundaryTangent i u)

def incomingFixedBoundaryDensity (i : IncomingChartIndex) : BoundaryCoord → ℝ≥0∞ :=
  boundaryDensity (incomingFixedBoundaryForm x d S hn i)

@[simp] theorem incomingFixedBoundaryForm_apply (i : IncomingChartIndex)
    (u v w : BoundaryCoord) :
    incomingFixedBoundaryForm x d S hn i u v w =
      incomingNativeBoundaryTensor x d S hn ((incomingFixedBoundaryChart i).symm u)
        (incomingFixedBoundaryTangent i u v) (incomingFixedBoundaryTangent i u w) := rfl

theorem incomingFixedBoundaryTangent_split (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    incomingFixedBoundaryTangent i u =
      (mfderiv (𝓡 3) (𝓡 3) (chartAt NativeBoundaryCoord i.val).symm
        (incomingBoundaryCoordinateEquiv.symm u)).comp
        incomingBoundaryCoordinateEquiv.symm.toContinuousLinearMap := by
  let e := chartAt NativeBoundaryCoord i.val
  have hmem : incomingBoundaryCoordinateEquiv.symm u ∈ e.target := by
    simpa only [incomingFixedBoundaryChart, incomingBoundaryChart_target, Set.mem_preimage] using hu
  have he : e.MDifferentiable (𝓡 3) (𝓡 3) := mdifferentiable_chart (I := 𝓡 3) i.val
  have hi := he.symm.mdifferentiableAt hmem
  have hc : HasMFDerivAt (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3)
      incomingBoundaryCoordinateEquiv.symm u
      incomingBoundaryCoordinateEquiv.symm.toContinuousLinearMap :=
    incomingBoundaryCoordinateEquiv.symm.toContinuousLinearMap.hasMFDerivAt
  exact (hi.hasMFDerivAt.comp u hc).mfderiv

theorem incomingFixedBoundaryTangent_injective (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    Function.Injective (incomingFixedBoundaryTangent i u) := by
  rw [incomingFixedBoundaryTangent_split i u hu]
  have hmem : incomingBoundaryCoordinateEquiv.symm u ∈ (chartAt NativeBoundaryCoord i.val).target := by
    simpa only [incomingFixedBoundaryChart, incomingBoundaryChart_target, Set.mem_preimage] using hu
  have he := mdifferentiable_chart (I := 𝓡 3) i.val
  exact (he.symm.mfderiv_injective hmem).comp incomingBoundaryCoordinateEquiv.symm.injective

theorem incomingFixedBoundaryForm_positive (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) (v : BoundaryCoord) (hv : v ≠ 0) :
    0 < incomingFixedBoundaryForm x d S hn i u v v := by
  apply incomingNativeBoundaryTensor_positive x d S hn
  intro h
  exact hv ((incomingFixedBoundaryTangent_injective i u hu) (h.trans (map_zero _).symm))

theorem incomingFixedBoundaryForm_symmetric (i : IncomingChartIndex) (u v w : BoundaryCoord) :
    incomingFixedBoundaryForm x d S hn i u v w =
      incomingFixedBoundaryForm x d S hn i u w v :=
  incomingNativeBoundaryTensor_symmetric x d S hn _ _ _

theorem incomingFixed_absoluteProductDensity (i : IncomingChartIndex) (p : Model) :
    ENNReal.ofReal (Real.sqrt
      |(actualProductGram (incomingFixedBoundaryForm x d S hn i p.1)).det|) =
      incomingFixedBoundaryDensity x d S hn i p.1 := by
  rw [actualProductGram_density]
  rfl

theorem incomingFixedBoundaryGram_is_original (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    SourcePositiveMetricGram.metricGram nativeBoundaryBasis
      (metricChartTensor (𝓡 3) (incomingNativeBoundaryTensor x d S hn) i.val (incomingBoundaryCoordinateEquiv.symm u)) =
        boundaryGram (incomingFixedBoundaryForm x d S hn i u) := by
  have hb (j : Fin 3) : incomingBoundaryCoordinateEquiv.symm (Pi.single j 1) = nativeBoundaryBasis j := by
    ext k
    simp [incomingBoundaryCoordinateEquiv, nativeBoundaryBasis, EuclideanSpace.basisFun_apply]
  ext j k
  change incomingNativeBoundaryTensor x d S hn ((chartAt NativeBoundaryCoord i.val).symm (incomingBoundaryCoordinateEquiv.symm u))
    (mfderiv (𝓡 3) (𝓡 3) (chartAt NativeBoundaryCoord i.val).symm
      (incomingBoundaryCoordinateEquiv.symm u) (nativeBoundaryBasis j))
    (mfderiv (𝓡 3) (𝓡 3) (chartAt NativeBoundaryCoord i.val).symm
      (incomingBoundaryCoordinateEquiv.symm u) (nativeBoundaryBasis k)) =
    incomingNativeBoundaryTensor x d S hn ((incomingFixedBoundaryChart i).symm u) (incomingFixedBoundaryTangent i u (Pi.single j 1)) (incomingFixedBoundaryTangent i u (Pi.single k 1))
  rw [incomingFixedBoundaryTangent_split i u hu]
  change incomingNativeBoundaryTensor x d S hn ((incomingFixedBoundaryChart i).symm u)
    ((mfderiv (𝓡 3) (𝓡 3) (chartAt NativeBoundaryCoord i.val).symm
      (incomingBoundaryCoordinateEquiv.symm u) : NativeBoundaryCoord →L[ℝ] NativeBoundaryCoord) (nativeBoundaryBasis j))
    ((mfderiv (𝓡 3) (𝓡 3) (chartAt NativeBoundaryCoord i.val).symm
      (incomingBoundaryCoordinateEquiv.symm u) : NativeBoundaryCoord →L[ℝ] NativeBoundaryCoord) (nativeBoundaryBasis k)) =
    incomingNativeBoundaryTensor x d S hn ((incomingFixedBoundaryChart i).symm u)
    ((mfderiv (𝓡 3) (𝓡 3) (chartAt NativeBoundaryCoord i.val).symm
      (incomingBoundaryCoordinateEquiv.symm u) : NativeBoundaryCoord →L[ℝ] NativeBoundaryCoord) (incomingBoundaryCoordinateEquiv.symm (Pi.single j 1)))
    ((mfderiv (𝓡 3) (𝓡 3) (chartAt NativeBoundaryCoord i.val).symm
      (incomingBoundaryCoordinateEquiv.symm u) : NativeBoundaryCoord →L[ℝ] NativeBoundaryCoord) (incomingBoundaryCoordinateEquiv.symm (Pi.single k 1)))
  rw [hb,hb]


/-- The norm presentation change preserves the established normalized Lebesgue volume. -/
theorem incomingBoundaryCoordinateEquiv_measurePreserving :
    MeasurePreserving incomingBoundaryCoordinateEquiv volume volume :=
  PiLp.volume_preserving_ofLp (Fin 3)

theorem incomingBoundaryCoordinateEquiv_symm_measurePreserving :
    MeasurePreserving incomingBoundaryCoordinateEquiv.symm volume volume :=
  PiLp.volume_preserving_toLp (Fin 3)

/-- The full native metric chart density, in the specified fixed coordinates. -/
theorem incomingFixedBoundaryDensity_is_original (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    cornerChartDensity (𝓡 3) nativeBoundaryBasis (incomingNativeBoundaryTensor x d S hn)
      i.val (incomingBoundaryCoordinateEquiv.symm u) =
      incomingFixedBoundaryDensity x d S hn i u := by
  let A := incomingFixedBoundaryForm x d S hn i u
  have hGram : SourcePositiveMetricGram.metricGram (Pi.basisFun ℝ (Fin 3)) A = boundaryGram A := by
    ext j k
    simp [SourcePositiveMetricGram.metricGram,boundaryGram]
  have hdet : 0 < (boundaryGram A).det := by
    rw [← hGram]
    exact SourcePositiveMetricGram.metricGram_det_pos _ A
      (incomingFixedBoundaryForm_symmetric x d S hn i u)
      (incomingFixedBoundaryForm_positive x d S hn i u hu)
  change ENNReal.ofReal (Real.sqrt
    (SourcePositiveMetricGram.metricGram nativeBoundaryBasis
      (metricChartTensor (𝓡 3) (incomingNativeBoundaryTensor x d S hn) i.val
        (incomingBoundaryCoordinateEquiv.symm u))).det) = _
  rw [incomingFixedBoundaryGram_is_original x d S hn i u hu]
  change ENNReal.ofReal (Real.sqrt (boundaryGram A).det) =
    ENNReal.ofReal (Real.sqrt |(boundaryGram A).det|)
  rw [abs_of_pos hdet]

/-- Canonical boundary volume has the absolute Gram density of the exact inverse
fixed chart; the original native measure is transported by the normalized
coordinate equivalence, with no extra scalar normalization. -/
theorem incomingBoundaryMeasure_fixedChart_gram_all
    (i : IncomingChartIndex) (Q : Set BoundaryCoord) (hQ : MeasurableSet Q)
    (hsub : Q ⊆ (incomingFixedBoundaryChart i).target) :
    incomingBoundaryMeasure x d S hS hn ((incomingFixedBoundaryChart i).symm '' Q) =
      ∫⁻ u in Q, incomingFixedBoundaryDensity x d S hn i u := by
  let e := chartAt NativeBoundaryCoord i.val
  let Qn := incomingBoundaryCoordinateEquiv.symm '' Q
  have hQn : MeasurableSet Qn :=
    incomingBoundaryCoordinateEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hQ
  have hsubn : Qn ⊆ e.target := by
    rintro _ ⟨u,hu,rfl⟩
    have h := hsub hu
    simpa only [incomingFixedBoundaryChart,incomingBoundaryChart_target,Set.mem_preimage] using h
  have himage : MeasurableSet (e.symm '' Qn) :=
    measurableSet_partialChart_image e.symm Qn hQn hsubn
  have h := SourceCornerChartImageMeasure.metricMeasure_chart_image
    (𝓡 3) volume nativeBoundaryBasis (incomingNativeBoundaryTensor x d S hn)
    (incomingBoundaryMeasure x d S hS hn) i.val (incomingBoundaryMeasure_chart x d S hS hn i.val)
    Qn hQn (by simpa [cornerChartTarget,e] using hsubn)
    (by simpa [cornerChartPoint,e] using himage)
  have heq : (incomingFixedBoundaryChart i).symm '' Q = e.symm '' Qn := by
    rw [show Qn = incomingBoundaryCoordinateEquiv.symm '' Q from rfl,← Set.image_comp]
    rfl
  rw [heq]
  change incomingBoundaryMeasure x d S hS hn (cornerChartPoint (𝓡 3) i.val '' Qn) = _
  rw [h]
  have hc := incomingBoundaryCoordinateEquiv_symm_measurePreserving.setLIntegral_comp_emb
    incomingBoundaryCoordinateEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (cornerChartDensity (𝓡 3) nativeBoundaryBasis (incomingNativeBoundaryTensor x d S hn) i.val) Q
  change (∫⁻ a in Q, cornerChartDensity (𝓡 3) nativeBoundaryBasis
    (incomingNativeBoundaryTensor x d S hn) i.val (incomingBoundaryCoordinateEquiv.symm a)) =
      ∫⁻ b in Qn, cornerChartDensity (𝓡 3) nativeBoundaryBasis
        (incomingNativeBoundaryTensor x d S hn) i.val b at hc
  rw [← hc]
  apply setLIntegral_congr_fun hQ
  intro u hu
  exact incomingFixedBoundaryDensity_is_original x d S hn i u (hsub hu)

theorem incomingCylinderMeasure_fixedChart_rectangle_all
    (i : IncomingChartIndex) (Q : Set BoundaryCoord) (J : Set ℝ)
    (hQ : MeasurableSet Q) (hsub : Q ⊆ (incomingFixedBoundaryChart i).target) :
    incomingCylinderMeasure x d S hS hn (((incomingFixedBoundaryChart i).symm '' Q) ×ˢ J) =
      (∫⁻ u in Q, incomingFixedBoundaryDensity x d S hn i u) * volume J := by
  rw [incomingCylinderMeasure,Measure.prod_prod,
    incomingBoundaryMeasure_fixedChart_gram_all x d S hS hn i Q hQ hsub]

#print axioms incomingBoundaryMeasure_exists
#print axioms incomingBoundaryMeasure_chart
#print axioms incomingFixedBoundaryForm_positive
#print axioms incomingBoundaryMeasure_fixedChart_gram_all

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41IncomingMeasure
