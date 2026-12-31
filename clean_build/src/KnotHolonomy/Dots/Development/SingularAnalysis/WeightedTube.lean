import KnotHolonomy.Dots.Development.SingularAnalysis.CircleRealization
import KnotHolonomy.Family.KnotBoundaryTorus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted angular domains on actual punctured-tube coordinates

The polar parametrization is constructed from the frozen actual tube and is
proved injective into `ℝ × Complement K`. The chosen measure is a MODEL
coordinate-product measure, not an asserted pullback of Riemannian volume.
Its density is `exp (2 ε |t|) r^(-1-2δ)` against `dt ds dr`, where ds is
normalized period-2π Haar measure. Equivalently it is the square of
`exp (ε |t|) r^(-δ-1)` times the model polar factor r. The meridian factor
is the normalized Haar circle realized in CircleRealization.

Only the angular graph domain is constructed here. Radial, longitudinal,
time weak derivatives and metric/Jacobian comparisons remain separate work.
-/
noncomputable section
open MeasureTheory Set
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.TwistedCircleDomain

namespace KnotHolonomy.Dots.Development.SingularAnalysis

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The puncture is excluded by an actual open radial interval. -/
abbrev TubeRadial (K : Representative) := Set.Ioo (0 : ℝ) (tubeRadius K)

/-- The non-meridional base: time, longitudinal angle, and actual positive tube radius. -/
abbrev TubeBase (K : Representative) := ℝ × (AddCircle (2 * Real.pi) × TubeRadial K)

abbrev TubePoint (K : Representative) := TubeBase K × Circle

def radialPolar (K : Representative) (p : TubeRadial K × Circle) : E2 :=
  (p.1 : ℝ) • circleCoordinates p.2

@[simp] theorem radialPolar_norm (K : Representative) (p : TubeRadial K × Circle) :
    ‖radialPolar K p‖ = (p.1 : ℝ) := by
  simp [radialPolar, norm_smul, Real.norm_eq_abs, abs_of_pos p.1.property.1]

theorem radialPolar_continuous (K : Representative) : Continuous (radialPolar K) := by
  unfold radialPolar
  exact (continuous_subtype_val.comp continuous_fst).smul
    ((circleCoordinates_contMDiff.continuous).comp continuous_snd)

theorem radialPolar_injective (K : Representative) : Function.Injective (radialPolar K) := by
  intro p q h
  have hr : (p.1 : ℝ) = (q.1 : ℝ) := by
    simpa only [radialPolar_norm] using congrArg norm h
  have hrad : p.1 = q.1 := Subtype.ext hr
  have hz : p.2 = q.2 := by
    apply circleCoordinates_injective
    apply smul_right_injective E2 (ne_of_gt p.1.property.1)
    simpa only [radialPolar, ← hr] using h
  exact Prod.ext hrad hz

/-- Uses the existing actual tube source and its exact longitude/meridian order. -/
def polarTubeSource (K : Representative) (p : TubePoint K) : Source :=
  (AddCircle.homeomorphCircle' p.1.2.1, radialPolar K (p.1.2.2, p.2))

theorem polarTubeSource_continuous (K : Representative) : Continuous (polarTubeSource K) := by
  unfold polarTubeSource
  apply Continuous.prodMk
  · exact AddCircle.homeomorphCircle'.continuous.comp (by fun_prop)
  · exact (radialPolar_continuous K).comp (by fun_prop)

theorem polarTubeSource_mem_closed (K : Representative) (p : TubePoint K) :
    polarTubeSource K p ∈ closedRadialDomain (tubeRadius K) := by
  change ‖radialPolar K (p.1.2.2, p.2)‖ ≤ tubeRadius K
  rw [radialPolar_norm]
  exact p.1.2.2.property.2.le

theorem polarTube_not_mem_knot (K : Representative) (p : TubePoint K) :
    tubeMap K (polarTubeSource K p) ∉ Set.range K := by
  rintro ⟨s, hs⟩
  have hz : (s, (0 : E2)) ∈ closedRadialDomain (tubeRadius K) := by
    change ‖(0 : E2)‖ ≤ tubeRadius K
    simpa using (tubeRadius_pos K).le
  have heq : tubeMap K (polarTubeSource K p) = tubeMap K (s, (0 : E2)) := by
    rw [tubeMap_zero]
    exact hs.symm
  have hsource := tubeMap_injOn_closed K (polarTubeSource_mem_closed K p) hz heq
  have hv : radialPolar K (p.1.2.2, p.2) = 0 := congrArg Prod.snd hsource
  have hn := radialPolar_norm K (p.1.2.2, p.2)
  rw [hv, norm_zero] at hn
  exact (ne_of_gt p.1.2.2.property.1) hn.symm

/-- A literal map into the actual four-dimensional complement cylinder. -/
def polarCylinder (K : Representative) (p : TubePoint K) : ℝ × Complement K :=
  (p.1.1, ⟨tubeMap K (polarTubeSource K p), polarTube_not_mem_knot K p⟩)

theorem polarCylinder_continuous (K : Representative) : Continuous (polarCylinder K) := by
  unfold polarCylinder
  apply Continuous.prodMk (by fun_prop)
  exact ((tubeMap_contMDiff K).continuous.comp (polarTubeSource_continuous K)).subtype_mk _

theorem polarCylinder_injective (K : Representative) : Function.Injective (polarCylinder K) := by
  intro p q h
  have ht : p.1.1 = q.1.1 := congrArg (fun x : ℝ × Complement K => x.1) h
  have heq : tubeMap K (polarTubeSource K p) = tubeMap K (polarTubeSource K q) :=
    congrArg (fun x : ℝ × Complement K => (x.2 : S3)) h
  have hs := tubeMap_injOn_closed K (polarTubeSource_mem_closed K p)
    (polarTubeSource_mem_closed K q) heq
  have hl : p.1.2.1 = q.1.2.1 := AddCircle.homeomorphCircle'.injective (congrArg Prod.fst hs)
  have hrz : (p.1.2.2, p.2) = (q.1.2.2, q.2) :=
    radialPolar_injective K (congrArg Prod.snd hs)
  apply Prod.ext
  · apply Prod.ext ht
    apply Prod.ext hl
    exact congrArg (fun x : TubeRadial K × Circle => x.1) hrz
  · exact congrArg (fun x : TubeRadial K × Circle => x.2) hrz

/-- Matching meridian coordinates for the Haar Fourier-circle realization. -/
def fourierPolarCylinder (K : Representative)
    (p : TubeBase K × AddCircle (2 * Real.pi)) : ℝ × Complement K :=
  polarCylinder K (p.1, AddCircle.homeomorphCircle' p.2)

theorem fourierPolarCylinder_continuous (K : Representative) : Continuous (fourierPolarCylinder K) :=
  (polarCylinder_continuous K).comp
    (continuous_fst.prodMk (AddCircle.homeomorphCircle'.continuous.comp continuous_snd))

theorem fourierPolarCylinder_injective (K : Representative) :
    Function.Injective (fourierPolarCylinder K) := by
  intro p q h
  have hp := polarCylinder_injective K h
  apply Prod.ext
  · exact congrArg (fun x : TubePoint K => x.1) hp
  · exact AddCircle.homeomorphCircle'.injective (congrArg (fun x : TubePoint K => x.2) hp)

/-- Lebesgue measure on the actual positive radial interval. -/
def tubeRadialMeasure (K : Representative) : Measure (TubeRadial K) :=
  Measure.comap (fun r : TubeRadial K => (r : ℝ)) volume

theorem tubeRadial_measurableEmbedding (K : Representative) :
    MeasurableEmbedding (fun r : TubeRadial K => (r : ℝ)) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioo

/-- The comap is the intended interval measure, not its totalized zero branch. -/
theorem tubeRadialMeasure_apply (K : Representative) (s : Set (TubeRadial K)) :
    tubeRadialMeasure K s = volume ((fun r : TubeRadial K => (r : ℝ)) '' s) :=
  comap_subtype_coe_apply measurableSet_Ioo volume s

theorem tubeRadialMeasure_univ (K : Representative) :
    tubeRadialMeasure K Set.univ = ENNReal.ofReal (tubeRadius K) := by
  rw [tubeRadialMeasure_apply]
  simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, Real.volume_Ioo, sub_zero]

theorem tubeRadialMeasure_ne_zero (K : Representative) : tubeRadialMeasure K ≠ 0 := by
  intro h
  have hu := tubeRadialMeasure_univ K
  have hz : ENNReal.ofReal (tubeRadius K) = 0 := by simpa [h] using hu.symm
  exact (ENNReal.ofReal_pos.mpr (tubeRadius_pos K)).ne' hz

instance tubeRadialMeasure_isFinite (K : Representative) : IsFiniteMeasure (tubeRadialMeasure K) where
  measure_univ_lt_top := by rw [tubeRadialMeasure_univ]; exact ENNReal.ofReal_lt_top

/-- Explicit coordinate product measure, with normalized longitudinal Haar measure. -/
def tubeCoordinateMeasure (K : Representative) : Measure (TubeBase K) :=
  volume.prod (AddCircle.haarAddCircle.prod
    (tubeRadialMeasure K))

instance tubeCoordinateMeasure_sigmaFinite (K : Representative) : SigmaFinite (tubeCoordinateMeasure K) := by
  unfold tubeCoordinateMeasure
  infer_instance

/-- A finite coordinate rectangle has strictly positive, explicitly computed mass. -/
theorem tubeCoordinateMeasure_rectangle (K : Representative) :
    tubeCoordinateMeasure K (Set.Ioo (0 : ℝ) 1 ×ˢ
      (Set.univ : Set (AddCircle (2 * Real.pi) × TubeRadial K))) =
        ENNReal.ofReal (tubeRadius K) := by
  rw [tubeCoordinateMeasure, Measure.prod_prod]
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  simp [Real.volume_Ioo, tubeRadialMeasure_univ]

theorem tubeCoordinateMeasure_ne_zero (K : Representative) : tubeCoordinateMeasure K ≠ 0 := by
  intro h
  have hr := tubeCoordinateMeasure_rectangle K
  have hz : ENNReal.ofReal (tubeRadius K) = 0 := by simpa [h] using hr.symm
  exact (ENNReal.ofReal_pos.mpr (tubeRadius_pos K)).ne' hz

def tubeDensity (K : Representative) (δ ε : ℝ) (p : TubeBase K) : ℝ :=
  Real.exp (2 * ε * |p.1|) * (p.2.2 : ℝ) ^ (-1 - 2 * δ)

theorem tubeDensity_pos (K : Representative) (δ ε : ℝ) (p : TubeBase K) :
    0 < tubeDensity K δ ε p :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos p.2.2.property.1 _)

theorem tubeDensity_measurable (K : Representative) (δ ε : ℝ) :
    Measurable (tubeDensity K δ ε) := by
  unfold tubeDensity
  fun_prop

/-- The angular graph weight. This is not the actual metric volume density. -/
def weightedTubeMeasure (K : Representative) (δ ε : ℝ) : Measure (TubeBase K) :=
  (tubeCoordinateMeasure K).withDensity (fun p => ENNReal.ofReal (tubeDensity K δ ε p))

instance weightedTubeMeasure_sigmaFinite (K : Representative) (δ ε : ℝ) :
    SigmaFinite (weightedTubeMeasure K δ ε) := by
  unfold weightedTubeMeasure
  infer_instance

/-- Positive weights preserve the actual coordinate a.e. relation. -/
theorem ae_weightedTubeMeasure_iff (K : Representative) (δ ε : ℝ) (P : TubeBase K → Prop) :
    (∀ᵐ p ∂weightedTubeMeasure K δ ε, P p) ↔ ∀ᵐ p ∂tubeCoordinateMeasure K, P p := by
  rw [weightedTubeMeasure, ae_withDensity_iff (tubeDensity_measurable K δ ε).ennreal_ofReal]
  have hpos : ∀ p, ENNReal.ofReal (tubeDensity K δ ε p) ≠ 0 :=
    fun p => (ENNReal.ofReal_pos.mpr (tubeDensity_pos K δ ε p)).ne'
  constructor
  · intro h
    filter_upwards [h] with p hp
    exact hp (hpos p)
  · intro h
    filter_upwards [h] with p hp
    exact fun _ => hp

/-- The weighted function space is not formed from a zero measure. -/
theorem weightedTubeMeasure_ne_zero (K : Representative) (δ ε : ℝ) :
    weightedTubeMeasure K δ ε ≠ 0 := by
  intro h
  have hfalse : ∀ᵐ p ∂weightedTubeMeasure K δ ε, False := by simp [h]
  have hbase := (ae_weightedTubeMeasure_iff K δ ε (fun _ => False)).mp hfalse
  exact tubeCoordinateMeasure_ne_zero K (by simpa using hbase)

/-- The precise square-weight convention, including the radial model Jacobian r. -/
theorem tubeDensity_eq_squareWeight (K : Representative) (δ ε : ℝ) (p : TubeBase K) :
    tubeDensity K δ ε p = (p.2.2 : ℝ) *
      (Real.exp (ε * |p.1|) * (p.2.2 : ℝ) ^ (-δ - 1)) ^ 2 := by
  have hr := p.2.2.property.1
  have hexp : Real.exp (2 * ε * |p.1|) = Real.exp (ε * |p.1|) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hpow : (p.2.2 : ℝ) ^ (-1 - 2 * δ) =
      (p.2.2 : ℝ) * ((p.2.2 : ℝ) ^ (-δ - 1)) ^ 2 := by
    calc
      (p.2.2 : ℝ) ^ (-1 - 2 * δ) =
          (p.2.2 : ℝ) ^ (1 + (-δ - 1) * 2) := by congr 1; ring
      _ = (p.2.2 : ℝ) ^ (1 : ℝ) * (p.2.2 : ℝ) ^ ((-δ - 1) * 2) :=
        Real.rpow_add hr _ _
      _ = _ := by rw [Real.rpow_one, Real.rpow_mul hr.le, Real.rpow_two]
  rw [tubeDensity, hexp, hpow]
  ring

/-- Weighted integration is explicitly integration with the declared coordinate density. -/
theorem integral_weightedTubeMeasure (K : Representative) (δ ε : ℝ) (f : TubeBase K → ℝ) :
    (∫ p, f p ∂weightedTubeMeasure K δ ε) =
      ∫ p, tubeDensity K δ ε p * f p ∂tubeCoordinateMeasure K := by
  rw [weightedTubeMeasure, integral_withDensity_eq_integral_toReal_smul
    (tubeDensity_measurable K δ ε).ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [ENNReal.toReal_ofReal (tubeDensity_pos K δ ε p).le, smul_eq_mul]

abbrev TubeAngularH1 (K : Representative) (δ ε : ℝ) := AngularH1 (weightedTubeMeasure K δ ε)
abbrev TubeAngularL2 (K : Representative) (δ ε : ℝ) := AngularL2 (weightedTubeMeasure K δ ε)

theorem tubeAngularH1_complete (K : Representative) (δ ε : ℝ) :
    CompleteSpace (TubeAngularH1 K δ ε) := angularH1_complete _

/-- The exact weighted norm with all radial/end exponents and the max fiber norm exposed. -/
theorem tubeAngularH1_norm_sq (K : Representative) (δ ε : ℝ) (u : TubeAngularH1 K δ ε) :
    ‖u‖ ^ 2 = ∫ p, tubeDensity K δ ε p *
      (max ‖valueProjection (u p)‖ ‖derivativeProjection (u p)‖) ^ 2 ∂tubeCoordinateMeasure K := by
  rw [angularH1_norm_sq, integral_weightedTubeMeasure]

/-- The same actual complete weighted domain works for all holonomy parameters. -/
def tubeAngularOperator (K : Representative) (δ ε ω : ℝ) :
    TubeAngularH1 K δ ε →L[ℂ] TubeAngularL2 K δ ε :=
  angularOperator (weightedTubeMeasure K δ ε) ω

/-- A genuine weighted estimate on the specified actual-tube coordinate model. -/
theorem tube_angular_coercive (K : Representative) (δ ε : ℝ) {a b ω : ℝ}
    (ha : 0 < a) (hb : b < 1 / 2) (hω : ω ∈ Set.Icc a b) (u : TubeAngularH1 K δ ε) :
    boundaryGap a b * ‖u‖ ≤ ‖tubeAngularOperator K δ ε ω u‖ :=
  angular_graph_coercive _ ha hb hω u

/-- The weighted unbounded angular graph is closed, with puncture and end weights fixed. -/
theorem tube_angular_graph_closed (K : Representative) (δ ε : ℝ) {ω : ℝ}
    (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    IsClosed (Set.range (angularGraphMap (weightedTubeMeasure K δ ε) ω)) :=
  angularGraph_isClosed _ hω0 hω1

/-- Inverse on the weighted angular domain; no global cylinder index claim. -/
def tubeAngularEquiv (K : Representative) (δ ε ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    TubeAngularH1 K δ ε ≃L[ℂ] TubeAngularL2 K δ ε :=
  angularEquiv _ ω hω0 hω1

theorem norm_tubeAngularOperator_sub_le (K : Representative) (δ ε ω ν : ℝ) :
    ‖tubeAngularOperator K δ ε ω - tubeAngularOperator K δ ε ν‖ ≤ 2 * |ω - ν| :=
  norm_angularOperator_sub_le _ ω ν

end KnotHolonomy.Dots.Development.SingularAnalysis
