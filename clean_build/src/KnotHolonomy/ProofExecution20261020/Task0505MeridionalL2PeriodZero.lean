import KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialPeriod
import KnotHolonomy.ProofExecution20261020.Task0505MeridionalAngularMetric
import KnotHolonomy.ProofExecution20261020.Task0505MeridionalDualEnergy
import KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertGauge
import KnotHolonomy.Dots.Development.SphereIntegration.ConeInnerPolarDensity
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! The actual original meridional period of a smooth closed finite-L2 field vanishes.
All physical fields and measures remain the original ones. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal
open Set Topology Filter Manifold Bundle MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Unknotting.DiagramEquivalence

namespace KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- Adjoint transport preserves the separately tagged trace-Hilbert norm. -/
private theorem adjoint_trace_hilbert_norm (G : SU2) (v : su2) :
    ‖toActual.symm (adjointLinear G v)‖ = ‖toActual.symm v‖ := by
  simpa only [gaugeLinear_apply, toActual.apply_symm_apply] using
    (gauge_norm G (toActual.symm v))

/-- The inverse of the actual original adjoint reconstruction is exactly an
actual inverse-frame adjoint map; only its trace-Hilbert norm is used. -/
private theorem inverse_reconstruction_hilbert_norm
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (x : Complement K) (v : su2) :
    ‖toActual.symm
        ((complementAdjointReconstruction K A hA hreg hflat b p x).symm v)‖ =
      ‖toActual.symm v‖ := by
  change ‖toActual.symm
      (reconstructedAdjointInverse (E := ComplementCoordinates)
        (complementParallelCover K A hA hreg hflat) A
        (complementParallelFrame K A hA hreg hflat)
        (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
        (complementParallelFrame_mvfderiv K A hA hreg hflat)
        (complementSimplyConnectedOpenCover K) p x v)‖ = ‖toActual.symm v‖
  unfold reconstructedAdjointInverse
  exact adjoint_trace_hilbert_norm _ v

/-- Optional scalar estimate: the operator norm is taken after transporting
ell to the actual Hilbert carrier, not in the raw max-norm su2 carrier. -/
private theorem transported_inverse_reconstruction_scalar_bound
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (ell : Module.Dual ℝ su2) (a z : SU2)
    (x : Complement K) (v : su2) :
    |ell (adjointLinear a (adjointLinear z
        ((complementAdjointReconstruction K A hA hreg hflat b p x).symm v)))| ≤
      ‖((ell.comp toActual.toLinearMap).toContinuousLinearMap)‖ * ‖toActual.symm v‖ := by
  let w : su2 :=
    (complementAdjointReconstruction K A hA hreg hflat b p x).symm v
  let ξ : HilbertSU2 := toActual.symm (adjointLinear a (adjointLinear z w))
  let F : HilbertSU2 →L[ℝ] ℝ :=
    (ell.comp toActual.toLinearMap).toContinuousLinearMap
  have hF : F ξ = ell (adjointLinear a (adjointLinear z w)) := by
    change ell (toActual (toActual.symm (adjointLinear a (adjointLinear z w)))) =
      ell (adjointLinear a (adjointLinear z w))
    rw [toActual.apply_symm_apply]
  have hξ : ‖ξ‖ = ‖toActual.symm v‖ := by
    dsimp only [ξ, w]
    rw [adjoint_trace_hilbert_norm, adjoint_trace_hilbert_norm,
      inverse_reconstruction_hilbert_norm K A hA hreg hflat b p x v]
  calc
    |ell (adjointLinear a (adjointLinear z
        ((complementAdjointReconstruction K A hA hreg hflat b p x).symm v)))| =
        ‖F ξ‖ := by rw [hF, Real.norm_eq_abs]
    _ ≤ ‖F‖ * ‖ξ‖ := F.le_opNorm ξ
    _ = ‖((ell.comp toActual.toLinearMap).toContinuousLinearMap)‖ *
        ‖toActual.symm v‖ := by rw [hξ]

private theorem parameterMeasure_isProbability :
    IsProbabilityMeasure
      (Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) := by
  change IsProbabilityMeasure (volume : Measure unitInterval)
  constructor
  rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Stronger than the requested continuous-f case: these total Bochner
integral conversion APIs require no integrability or continuity premise. -/
private theorem positiveLoop_integral_eq_haar (f : Circle → ℝ) :
    (∫ t : unitInterval, f (positiveLoop t)
      ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ))) =
    ∫ z : AddCircle (2 * Real.pi), f (AddCircle.homeomorphCircle' z)
      ∂AddCircle.haarAddCircle := by
  have hTpos : 0 < 2 * Real.pi := by positivity
  let : Fact (0 < 2 * Real.pi) := ⟨hTpos⟩
  let G : AddCircle (2 * Real.pi) → ℝ :=
    fun z => f (AddCircle.homeomorphCircle' z)
  let F : ℝ → ℝ := fun x => G (x : AddCircle (2 * Real.pi))
  have hsub :
      (∫ t : unitInterval, f (positiveLoop t)
        ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ))) =
        ∫ x in Icc (0 : ℝ) 1, F ((2 * Real.pi) * x) := by
    calc
      _ = ∫ t : unitInterval, F ((2 * Real.pi) * (t : ℝ))
          ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by
          simp only [F, G, positiveLoop_apply, AddCircle.homeomorphCircle'_apply_mk])
      _ = _ := integral_subtype_comap
        (μ := (volume : Measure ℝ)) (s := Icc (0 : ℝ) 1)
        measurableSet_Icc (fun x : ℝ => F ((2 * Real.pi) * x))
  have hscale : (∫ x in (0 : ℝ)..1, F ((2 * Real.pi) * x)) =
      (2 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), F x := by
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.integral_comp_mul_left
        (f := F) (a := (0 : ℝ)) (b := 1) (c := 2 * Real.pi) hTpos.ne')
  have hpre : (∫ x in (0 : ℝ)..(2 * Real.pi), F x) =
      ∫ z : AddCircle (2 * Real.pi), G z := by
    simpa only [F, zero_add] using
      (AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 G)
  change (∫ t : unitInterval, f (positiveLoop t)
    ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ))) =
      ∫ z : AddCircle (2 * Real.pi), G z ∂AddCircle.haarAddCircle
  calc
    _ = ∫ x in Icc (0 : ℝ) 1, F ((2 * Real.pi) * x) := hsub
    _ = ∫ x in (0 : ℝ)..1, F ((2 * Real.pi) * x) := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
    _ = (2 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), F x := hscale
    _ = (2 * Real.pi)⁻¹ • ∫ z : AddCircle (2 * Real.pi), G z := by rw [hpre]
    _ = ∫ z : AddCircle (2 * Real.pi), G z ∂AddCircle.haarAddCircle :=
      (AddCircle.integral_haarAddCircle (T := 2 * Real.pi) (f := G)).symm

private theorem probability_integral_sq_le
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ)
    (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let c : ℝ := ∫ x, f x ∂μ
  have hlin : Integrable (fun x => (2 * c) * f x) μ :=
    hf.const_mul (2 * c)
  have hsub :
      Integrable (fun x => f x ^ 2 - (2 * c) * f x) μ :=
    hf2.sub hlin
  have hcI : Integrable (fun _ : α => c ^ 2) μ :=
    integrable_const (c ^ 2)
  have hcEq : (∫ _ : α, c ^ 2 ∂μ) = c ^ 2 :=
    integral_eq_const (Filter.Eventually.of_forall fun _ => rfl)
  have hexp :
      (∫ x, (f x - c) ^ 2 ∂μ) =
        (∫ x, f x ^ 2 ∂μ) - (2 * c) * c + c ^ 2 := by
    calc
      (∫ x, (f x - c) ^ 2 ∂μ) =
          ∫ x, (f x ^ 2 - (2 * c) * f x) + c ^ 2 ∂μ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by ring
      _ = (∫ x, f x ^ 2 ∂μ) - (2 * c) * c + c ^ 2 := by
            rw [integral_add hsub hcI, integral_sub hf2 hlin,
              integral_const_mul, hcEq]
  have hnonneg : (0 : ℝ) ≤ ∫ x, (f x - c) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg (f x - c)
  rw [hexp] at hnonneg
  change c ^ 2 ≤ ∫ x, f x ^ 2 ∂μ
  nlinarith [hnonneg]

/-- The literal positive tube-radius Lebesgue measure has divergent reciprocal mass. -/
private theorem radial_inverse_lintegral_eq_top
    (K : Representative) (R : ℝ) (hR : 0 < R)
    (hRt : R < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K) :
    (∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R},
      ENNReal.ofReal ((r : ℝ)⁻¹) ∂tubeRadialMeasure K) = (⊤ : ENNReal) := by
  classical
  let μR : Measure (TubeRadial K) :=
    (tubeRadialMeasure K).restrict {r : TubeRadial K | (r : ℝ) < R}
  have hmap0 :
      (tubeRadialMeasure K).map (fun r : TubeRadial K => (r : ℝ)) =
        (volume : Measure ℝ).restrict
          (Ioo (0 : ℝ) (KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K)) := by
    exact _root_.map_comap_subtype_coe
      (s := Ioo (0 : ℝ) (KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K))
      measurableSet_Ioo (volume : Measure ℝ)
  have hsets :
      Iio R ∩ Ioo (0 : ℝ) (KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K) =
        Ioo (0 : ℝ) R := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.2.1, hx.1⟩
    · intro hx
      exact ⟨hx.2, ⟨hx.1, hx.2.trans hRt⟩⟩
  have hmap :
      μR.map (fun r : TubeRadial K => (r : ℝ)) =
        (volume : Measure ℝ).restrict (Ioo (0 : ℝ) R) := by
    change
      ((tubeRadialMeasure K).restrict
        ((fun r : TubeRadial K => (r : ℝ)) ⁻¹' Iio R)).map
          (fun r : TubeRadial K => (r : ℝ)) =
        (volume : Measure ℝ).restrict (Ioo (0 : ℝ) R)
    rw [← Measure.restrict_map (tubeRadial_measurableEmbedding K).measurable
      (measurableSet_Iio : MeasurableSet (Iio R))]
    rw [hmap0, Measure.restrict_restrict measurableSet_Iio, hsets]
  by_contra hfinite
  have hmeas : AEStronglyMeasurable
      (fun r : TubeRadial K => (r : ℝ)⁻¹) μR :=
    (measurable_inv.comp measurable_subtype_coe).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[μR] (fun r : TubeRadial K => (r : ℝ)⁻¹) :=
    Filter.Eventually.of_forall (fun r => inv_nonneg.mpr r.property.1.le)
  have hsub : Integrable (fun r : TubeRadial K => (r : ℝ)⁻¹) μR :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).1 hfinite
  have hpush : Integrable (fun x : ℝ => x⁻¹)
      (μR.map (fun r : TubeRadial K => (r : ℝ))) := by
    apply (tubeRadial_measurableEmbedding K).integrable_map_iff.2
    exact hsub
  have hreal : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo (0 : ℝ) R) volume := by
    change Integrable (fun x : ℝ => x⁻¹)
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) R))
    rw [← hmap]
    exact hpush
  have hhalf : (0 : ℝ) < R / 2 := half_pos hR
  have hioc : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc (0 : ℝ) (R / 2)) volume :=
    hreal.mono_set (by
      intro x hx
      exact ⟨hx.1, hx.2.trans_lt (half_lt_self hR)⟩)
  have hinterval : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 (R / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf.le).2 hioc
  rcases intervalIntegrable_inv_iff.mp hinterval with heq | hnot
  · exact (ne_of_lt hhalf) heq
  · apply hnot
    change min (0 : ℝ) (R / 2) ≤ 0 ∧ 0 ≤ max (0 : ℝ) (R / 2)
    exact ⟨min_le_left _ _, le_max_left _ _⟩

private theorem radial_energy_contradiction
    (K : Representative) (R : ℝ) (hR : 0 < R)
    (hRt : R < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K)
    (c : ℝ) (hc : 0 < c) (F : TubeRadial K → ENNReal)
    (hF : (∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R},
      F r ∂tubeRadialMeasure K) ≠ (⊤ : ENNReal))
    (hle : ∀ r : TubeRadial K, (r : ℝ) < R →
      ENNReal.ofReal (c * (r : ℝ)⁻¹) ≤ F r) : False := by
  have hA : MeasurableSet {r : TubeRadial K | (r : ℝ) < R} :=
    measurableSet_Iio.preimage measurable_subtype_coe
  have hc0 : ENNReal.ofReal c ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hc)
  have hlower :
      (∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R},
        ENNReal.ofReal (c * (r : ℝ)⁻¹) ∂tubeRadialMeasure K) = (⊤ : ENNReal) := by
    simp_rw [ENNReal.ofReal_mul hc.le]
    rw [lintegral_const_mul' (ENNReal.ofReal c)
      (fun r : TubeRadial K => ENNReal.ofReal ((r : ℝ)⁻¹))
      ENNReal.ofReal_ne_top]
    rw [radial_inverse_lintegral_eq_top K R hR hRt]
    simp [hc0]
  have hae :
      ∀ᵐ r : TubeRadial K ∂(tubeRadialMeasure K).restrict
          {r : TubeRadial K | (r : ℝ) < R},
        ENNReal.ofReal (c * (r : ℝ)⁻¹) ≤ F r :=
    (ae_restrict_mem hA).mono (fun r hr => hle r hr)
  have hmono := lintegral_mono_ae hae
  rw [hlower] at hmono
  exact hF (top_unique hmono)

private def actualEnergy (K : Representative) (nu : ℝ) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K) (x : Complement K) : ℝ :=
  ‖fieldCoordinates K nu z₀ (smoothNativeField K (originalPhysicalExtended K B)) x‖ ^ 2

private theorem actualEnergy_nonneg (K : Representative) (nu : ℝ) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K) (x : Complement K) :
    0 ≤ actualEnergy K nu z₀ B x := sq_nonneg _

private theorem actualEnergy_continuous (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (B : ComplementOriginalSmoothOneForms K) :
    Continuous (actualEnergy K nu z₀ B) := by
  exact (smoothNativeField_coordinates_continuous K hnu z₀
    (originalPhysicalExtended K B)).norm.pow 2

private theorem actualEnergy_ennreal_measurable (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (B : ComplementOriginalSmoothOneForms K) :
    Measurable (fun x => ENNReal.ofReal (actualEnergy K nu z₀ B x)) :=
  (actualEnergy_continuous K hnu z₀ B).measurable.ennreal_ofReal

private theorem actualEnergy_integrable (K : Representative) (nu : ℝ) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K)
    (hB : NativeMemL2 K nu z₀ (smoothNativeField K (originalPhysicalExtended K B))) :
    Integrable (actualEnergy K nu z₀ B) (patchedConeMeasure K nu) := by
  have h : MemLp (fieldCoordinates K nu z₀
      (smoothNativeField K (originalPhysicalExtended K B))) 2 (patchedConeMeasure K nu) := hB
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

private def polarAngularEnergy (K : Representative) (nu : ℝ) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K) (s : TubeAngle) (r : TubeRadial K) : ENNReal :=
  ∫⁻ z : TubeAngle, ENNReal.ofReal
    (actualEnergy K nu z₀ B (tubePolarPoint K s r z)) ∂AddCircle.haarAddCircle

private theorem polarAngularEnergy_measurable (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (B : ComplementOriginalSmoothOneForms K) :
    Measurable (fun p : TubeAngle × TubeRadial K =>
      polarAngularEnergy K nu z₀ B p.1 p.2) := by
  unfold polarAngularEnergy
  refine Measurable.lintegral_prod_right'
    (ν := (AddCircle.haarAddCircle : Measure TubeAngle))
    (f := fun q : (TubeAngle × TubeRadial K) × TubeAngle => ENNReal.ofReal
      (actualEnergy K nu z₀ B (tubePolarPoint K q.1.1 q.1.2 q.2))) ?_
  let g : ((TubeAngle × TubeRadial K) × TubeAngle) →
      TubeAngle × (TubeRadial K × TubeAngle) := fun p => (p.1.1, (p.1.2, p.2))
  have hg : Continuous g := by fun_prop
  have hp : Continuous (fun p : (TubeAngle × TubeRadial K) × TubeAngle =>
      tubePolarPoint K p.1.1 p.1.2 p.2) :=
    (tubePolarPoint_continuous K).comp (f := g) hg
  have hE : Measurable (fun x : Complement K =>
      ENNReal.ofReal (actualEnergy K nu z₀ B x)) :=
    actualEnergy_ennreal_measurable K hnu z₀ B
  exact hE.comp hp.measurable

private def longitudinalRadialEnergy (K : Representative) (nu : ℝ) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K) (R : ℝ) (s : TubeAngle) : ENNReal :=
  ∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R},
    ENNReal.ofReal (r : ℝ) *
      ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
        polarAngularEnergy K nu z₀ B s r ∂tubeRadialMeasure K

private theorem longitudinalRadialEnergy_measurable (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (B : ComplementOriginalSmoothOneForms K) (R : ℝ) :
    Measurable (longitudinalRadialEnergy K nu z₀ B R) := by
  unfold longitudinalRadialEnergy
  refine Measurable.lintegral_prod_right'
    (ν := (tubeRadialMeasure K).restrict {r : TubeRadial K | (r : ℝ) < R})
    (f := fun q : TubeAngle × TubeRadial K => ENNReal.ofReal (q.2 : ℝ) *
      ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' q.1) / nu) *
        polarAngularEnergy K nu z₀ B q.1 q.2) ?_
  have hr : Measurable (fun p : TubeAngle × TubeRadial K => ENNReal.ofReal (p.2 : ℝ)) :=
    (measurable_subtype_coe.comp measurable_snd).ennreal_ofReal
  have hs : Measurable (fun p : TubeAngle × TubeRadial K => ENNReal.ofReal
      (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' p.1) / nu)) :=
    ((((tubeLongitudinalSpeed_continuous K).comp
      (AddCircle.homeomorphCircle'.continuous.comp continuous_fst)).measurable).div_const nu).ennreal_ofReal
  exact (hr.mul hs).mul (polarAngularEnergy_measurable K hnu z₀ B)

private theorem exists_finite_longitude (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (B : ComplementOriginalSmoothOneForms K)
    (hB : NativeMemL2 K nu z₀ (smoothNativeField K (originalPhysicalExtended K B)))
    (R : ℝ) (hR : R ≤ innerRadius K) :
    ∃ s : TubeAngle, longitudinalRadialEnergy K nu z₀ B R s ≠ (⊤ : ENNReal) := by
  have hsmallI : Integrable (actualEnergy K nu z₀ B)
      ((patchedConeMeasure K nu).restrict (complementTubeBall K R)) :=
    (actualEnergy_integrable K nu z₀ B hB).mono_measure Measure.restrict_le_self
  have hsmall : (∫⁻ x in complementTubeBall K R,
      ENNReal.ofReal (actualEnergy K nu z₀ B x) ∂patchedConeMeasure K nu) ≠ (⊤ : ENNReal) :=
    (lintegral_ofReal_ne_top_iff_integrable hsmallI.aestronglyMeasurable
      (Filter.Eventually.of_forall (actualEnergy_nonneg K nu z₀ B))).2 hsmallI
  have hpolar : (∫⁻ x in complementTubeBall K R,
      ENNReal.ofReal (actualEnergy K nu z₀ B x) ∂patchedConeMeasure K nu) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) *
        ∫⁻ s : TubeAngle, longitudinalRadialEnergy K nu z₀ B R s ∂AddCircle.haarAddCircle := by
    simpa only [longitudinalRadialEnergy, polarAngularEnergy] using
      patchedConeMeasure_lintegral_inner_haarPolar K hnu hR
        (fun x => ENNReal.ofReal (actualEnergy K nu z₀ B x))
        (actualEnergy_ennreal_measurable K hnu.ne' z₀ B)
  have htotal : (∫⁻ s : TubeAngle, longitudinalRadialEnergy K nu z₀ B R s
      ∂AddCircle.haarAddCircle) ≠ (⊤ : ENNReal) := by
    intro ht
    have hc : ENNReal.ofReal ((2 * Real.pi) ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (by positivity : 0 < 2 * Real.pi))).ne'
    apply hsmall
    rw [hpolar, ht]
    simp [hc]
  obtain ⟨s, hs⟩ := (ae_lt_top (longitudinalRadialEnergy_measurable K hnu.ne' z₀ B R)
    htotal).exists
  exact ⟨s, hs.ne⟩

private def scalarBoundConstant (nu : ℝ) (ell : Module.Dual ℝ su2) : ℝ :=
  3 * (‖((ell.comp toActual.toLinearMap).toContinuousLinearMap)‖ + 1) ^ 2 *
    (2 * Real.pi) ^ 2 * (nu⁻¹) ^ 2

private theorem scalarBoundConstant_pos {nu : ℝ} (hnu : 0 < nu)
    (ell : Module.Dual ℝ su2) : 0 < scalarBoundConstant nu ell := by
  unfold scalarBoundConstant
  positivity

private theorem original_scalar_angular_sq_bound
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (B : complementOriginalClosedOneForms K A hA)
    (ell : Module.Dual ℝ su2) (a z : SU2)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (hrI : r ≤ innerRadius K)
    (s theta : Circle) :
    let Phi := radialMeridianCircleMap K r hr hrR s
    let x := Phi theta
    let u := mfderiv (𝓡 1) (𝓡 3) Phi theta
      (DiagramReparametrization.angularDirection theta)
    (ell (adjointLinear a (adjointLinear z
      ((complementAdjointReconstruction K A hA hreg hflat b p x).symm
        (B.val x ((2 * Real.pi) • u)))))) ^ 2 ≤
      scalarBoundConstant nu ell * r ^ 2 * actualEnergy K nu z₀ B.val x := by
  dsimp only
  let Phi := radialMeridianCircleMap K r hr hrR s
  let x := Phi theta
  let u := mfderiv (𝓡 1) (𝓡 3) Phi theta
    (DiagramReparametrization.angularDirection theta)
  let E := complementAdjointReconstruction K A hA hreg hflat b p
  let L : HilbertSU2 →L[ℝ] ℝ :=
    (ell.comp toActual.toLinearMap).toContinuousLinearMap
  let q : ℝ := ell (adjointLinear a (adjointLinear z ((E x).symm (B.val x u))))
  have hphys : toActual.symm (B.val x u) = (originalPhysicalExtended K B.val).2 x u := by
    apply toActual.injective
    rw [toActual.apply_symm_apply]
    exact (originalPhysicalExtended_apply K B.val x u).2.symm
  have hs : |q| ≤ ‖L‖ * ‖(originalPhysicalExtended K B.val).2 x u‖ := by
    have h := transported_inverse_reconstruction_scalar_bound K A hA hreg hflat b p
      ell a z x (B.val x u)
    rw [hphys] at h
    exact h
  have hs2 : q ^ 2 ≤ ‖L‖ ^ 2 * ‖(originalPhysicalExtended K B.val).2 x u‖ ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg q)
      (mul_nonneg (norm_nonneg L) (norm_nonneg _))).mpr hs
    simpa only [sq_abs, mul_pow] using h
  have hm : patchedConeInner K nu x u u = (nu⁻¹ * r) ^ 2 :=
    (Task0505MeridionalAngularMetric.radial_meridian_angular_metric K nu r hr hrR s theta).2.2 hrI
  have hd : ‖(originalPhysicalExtended K B.val).2 x u‖ ^ 2 ≤
      3 * actualEnergy K nu z₀ B.val x * (nu⁻¹ * r) ^ 2 := by
    have h := Task0505MeridionalDualEnergy.native_field_one_form_eval_norm_sq_le
      K hnu.ne' z₀ (smoothNativeField K (originalPhysicalExtended K B.val)) x u
    change ‖(originalPhysicalExtended K B.val).2 x u‖ ^ 2 ≤
      3 * actualEnergy K nu z₀ B.val x * patchedConeInner K nu x u u at h
    rw [hm] at h
    exact h
  have hq : q ^ 2 ≤ ‖L‖ ^ 2 *
      (3 * actualEnergy K nu z₀ B.val x * (nu⁻¹ * r) ^ 2) :=
    hs2.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg ‖L‖))
  have hpad : ‖L‖ ^ 2 ≤ (‖L‖ + 1) ^ 2 := by nlinarith [norm_nonneg L]
  have he : 0 ≤ 3 * actualEnergy K nu z₀ B.val x * (nu⁻¹ * r) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (actualEnergy_nonneg K nu z₀ B.val x)) (sq_nonneg _)
  have hlin : ell (adjointLinear a (adjointLinear z
      ((E x).symm (B.val x ((2 * Real.pi) • u))))) = (2 * Real.pi) * q := by
    simp only [map_smul, smul_eq_mul, q]
  calc
    _ = (2 * Real.pi) ^ 2 * q ^ 2 := by rw [hlin, mul_pow]
    _ ≤ (2 * Real.pi) ^ 2 * (‖L‖ ^ 2 *
        (3 * actualEnergy K nu z₀ B.val x * (nu⁻¹ * r) ^ 2)) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ ≤ (2 * Real.pi) ^ 2 * ((‖L‖ + 1) ^ 2 *
        (3 * actualEnergy K nu z₀ B.val x * (nu⁻¹ * r) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpad he) (sq_nonneg _)
    _ = scalarBoundConstant nu ell * r ^ 2 * actualEnergy K nu z₀ B.val x := by
      dsimp [scalarBoundConstant, L]
      ring

private theorem polar_point_eq_radial (K : Representative)
    (s : TubeAngle) (r : TubeRadial K) (z : TubeAngle) :
    tubePolarPoint K s r z =
      radialMeridianCircleMap K (r : ℝ) r.property.1 r.property.2
        (AddCircle.homeomorphCircle' s) (AddCircle.homeomorphCircle' z) := by
  apply Subtype.ext
  rw [tubePolarPoint_coe]
  rfl

private theorem compact_angular_energy_integrable (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (B : ComplementOriginalSmoothOneForms K)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle) :
    Integrable (fun z : TubeAngle => actualEnergy K nu z₀ B
      (radialMeridianCircleMap K r hr hrR s (AddCircle.homeomorphCircle' z)))
      AddCircle.haarAddCircle := by
  have hc : Continuous (fun z : TubeAngle => actualEnergy K nu z₀ B
      (radialMeridianCircleMap K r hr hrR s (AddCircle.homeomorphCircle' z))) :=
    (actualEnergy_continuous K hnu z₀ B).comp
      ((radialMeridianCircleMap K r hr hrR s).contMDiff.continuous.comp
        AddCircle.homeomorphCircle'.continuous)
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hc.continuousOn.integrableOn_compact isCompact_univ

private theorem polarAngularEnergy_eq_ofReal_integral
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K) (s : TubeAngle) (r : TubeRadial K) :
    polarAngularEnergy K nu z₀ B s r =
      ENNReal.ofReal (∫ z : TubeAngle, actualEnergy K nu z₀ B
        (radialMeridianCircleMap K (r : ℝ) r.property.1 r.property.2
          (AddCircle.homeomorphCircle' s) (AddCircle.homeomorphCircle' z))
        ∂AddCircle.haarAddCircle) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (compact_angular_energy_integrable K hnu z₀ B (r : ℝ) r.property.1 r.property.2
      (AddCircle.homeomorphCircle' s))
    (Filter.Eventually.of_forall fun z => actualEnergy_nonneg K nu z₀ B _)]
  unfold polarAngularEnergy
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall (fun z =>
    congrArg (fun x : Complement K => ENNReal.ofReal (actualEnergy K nu z₀ B x))
      (polar_point_eq_radial K s r z))

private theorem original_period_sq_le_angular_energy
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (B : complementOriginalClosedOneForms K A hA)
    (ell : Module.Dual ℝ su2)
    (hell : ell.comp (adjointLinear
      (complementFlatHolonomy K A hA hreg hflat b (collarBasedPositiveMeridian K b p))) = ell)
    (r : ℝ) (hr : 0 < r) (hle : r ≤ collarBaseRadius K) (s : Circle) :
    let ρ := complementFlatHolonomy K A hA hreg hflat b
    let α := (complementClosedReconstruction K A hA hreg hflat b p).symm B
    let μ := collarBasedPositiveMeridian K b p
    let hrR : r < tubeRadius K := hle.trans_lt (collarBaseRadius_lt_tube K)
    (ell (complementClosedFormCocycle K b p ρ α μ)) ^ 2 ≤
      scalarBoundConstant nu ell * r ^ 2 *
        ∫ z : TubeAngle, actualEnergy K nu z₀ B.val
          (radialMeridianCircleMap K r hr hrR s (AddCircle.homeomorphCircle' z))
          ∂AddCircle.haarAddCircle := by
  dsimp only
  let ρ := complementFlatHolonomy K A hA hreg hflat b
  let C := complementSimplyConnectedOpenCover K
  let α := (complementClosedReconstruction K A hA hreg hflat b p).symm B
  let μ := collarBasedPositiveMeridian K b p
  let hrR : r < tubeRadius K := hle.trans_lt (collarBaseRadius_lt_tube K)
  let Phi := radialMeridianCircleMap K r hr hrR s
  let γ := positiveLoop.map Phi.contMDiff.continuous
  let η0 := collarRadialWhisker K b p
  let g := representationBaseFrame C p ρ
  let E := complementAdjointReconstruction K A hA hreg hflat b p
  let P : ℝ := ell (complementClosedFormCocycle K b p ρ α μ)
  let μdt := Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)
  let : IsProbabilityMeasure μdt := parameterMeasure_isProbability
  obtain ⟨delta, _hcoherent, hperiod⟩ :=
    Task0505MeridionalRadialPeriod.original_coherent_radial_transported_period
      K A hA hreg hflat b p B r hr hle s
  let η := η0.trans (Path.Homotopic.Quotient.mk delta)
  let f : unitInterval → ℝ := fun t =>
    ell (adjointLinear g⁻¹
      (adjointLinear
        ((representationTransport ρ (bundlePathFrame C p)
          (η.trans ((Path.Homotopic.Quotient.mk (γ.subpath 0 t)).cast
            γ.source.symm rfl)))⁻¹)
        ((E (γ t)).symm
          (B.val (γ t) ((2 * Real.pi) •
            mfderiv (𝓡 1) (𝓡 3) Phi (positiveLoop t)
              (DiagramReparametrization.angularDirection (positiveLoop t)))))))
  have hp : P = ∫ t, f t ∂μdt := hperiod ell hell
  have hbound (t : unitInterval) :
      f t ^ 2 ≤ scalarBoundConstant nu ell * r ^ 2 *
        actualEnergy K nu z₀ B.val (γ t) := by
    exact original_scalar_angular_sq_bound K hnu z₀ A hA hreg hflat b p B ell
      g⁻¹
      ((representationTransport ρ (bundlePathFrame C p)
        (η.trans ((Path.Homotopic.Quotient.mk (γ.subpath 0 t)).cast
          γ.source.symm rfl)))⁻¹)
      r hr hrR (hle.trans (collarBaseRadius_lt_inner K).le) s (positiveLoop t)
  have hEcont : Continuous (fun t : unitInterval => actualEnergy K nu z₀ B.val (γ t)) :=
    (actualEnergy_continuous K hnu.ne' z₀ B.val).comp γ.continuous
  have hEI : Integrable (fun t : unitInterval => actualEnergy K nu z₀ B.val (γ t)) μdt := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      hEcont.continuousOn.integrableOn_compact isCompact_univ
  have hscaleI := hEI.const_mul (scalarBoundConstant nu ell * r ^ 2)
  have hcoeff : 0 ≤ scalarBoundConstant nu ell * r ^ 2 :=
    mul_nonneg (scalarBoundConstant_pos hnu ell).le (sq_nonneg r)
  have hhaar : (∫ t : unitInterval, actualEnergy K nu z₀ B.val (γ t) ∂μdt) =
      ∫ z : TubeAngle, actualEnergy K nu z₀ B.val
        (Phi (AddCircle.homeomorphCircle' z)) ∂AddCircle.haarAddCircle := by
    exact positiveLoop_integral_eq_haar (fun theta => actualEnergy K nu z₀ B.val (Phi theta))
  by_cases hP : P = 0
  · change P ^ 2 ≤ _
    rw [hP, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg hcoeff (integral_nonneg fun z => actualEnergy_nonneg K nu z₀ B.val _)
  · have hf : Integrable f μdt := Integrable.of_integral_ne_zero (by rw [← hp]; exact hP)
    have hf2meas : AEStronglyMeasurable (fun t => f t ^ 2) μdt := by
      have hff : (fun t => f t ^ 2) = f * f := by
        funext t
        change f t ^ 2 = f t * f t
        exact pow_two (f t)
      rw [hff]
      exact hf.aestronglyMeasurable.mul hf.aestronglyMeasurable
    have hf2 : Integrable (fun t => f t ^ 2) μdt :=
      hscaleI.mono' hf2meas (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f t))]
        exact hbound t)
    have hmean := probability_integral_sq_le μdt f hf hf2
    have hcompare := integral_mono_ae hf2 hscaleI
      (Filter.Eventually.of_forall hbound)
    calc
      P ^ 2 = (∫ t, f t ∂μdt) ^ 2 := by rw [hp]
      _ ≤ ∫ t, f t ^ 2 ∂μdt := hmean
      _ ≤ ∫ t, scalarBoundConstant nu ell * r ^ 2 *
          actualEnergy K nu z₀ B.val (γ t) ∂μdt := hcompare
      _ = scalarBoundConstant nu ell * r ^ 2 *
          ∫ z : TubeAngle, actualEnergy K nu z₀ B.val
            (Phi (AddCircle.homeomorphCircle' z)) ∂AddCircle.haarAddCircle := by
        rw [integral_const_mul, hhaar]

/-- Finite energy kills every scalar obstruction fixed by the literal meridian. -/
theorem original_closed_L2_collar_period_zero
    (K : Representative) (nu : ℝ) (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (B : complementOriginalClosedOneForms K A hA)
    (hB : NativeMemL2 K nu z₀
      (smoothNativeField K (originalPhysicalExtended K B.val))) :
    let ρ := complementFlatHolonomy K A hA hreg hflat b
    let α := (complementClosedReconstruction K A hA hreg hflat b p).symm B
    let μ := collarBasedPositiveMeridian K b p
    ∀ ell : Module.Dual ℝ su2,
      ell.comp (adjointLinear (ρ μ)) = ell →
      ell (complementClosedFormCocycle K b p ρ α μ) = 0 := by
  classical
  dsimp only
  let ρ := complementFlatHolonomy K A hA hreg hflat b
  let α := (complementClosedReconstruction K A hA hreg hflat b p).symm B
  let μ := collarBasedPositiveMeridian K b p
  intro ell hell
  let P : ℝ := ell (complementClosedFormCocycle K b p ρ α μ)
  change P = 0
  by_contra hP
  let C : ℝ := scalarBoundConstant nu ell
  have hC : 0 < C := scalarBoundConstant_pos hnu ell
  let R : ℝ := collarBaseRadius K
  have hR : 0 < R := collarBaseRadius_pos K
  have hRt : R < tubeRadius K := collarBaseRadius_lt_tube K
  obtain ⟨s, hsfinite⟩ := exists_finite_longitude K hnu z₀ B.val hB R
    (collarBaseRadius_lt_inner K).le
  let d : ℝ := tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu
  have hd : 0 < d := div_pos (tubeLongitudinalSpeed_pos K _) hnu
  let c : ℝ := (P ^ 2 / C) * d
  have hc : 0 < c := mul_pos (div_pos (sq_pos_of_ne_zero hP) hC) hd
  apply radial_energy_contradiction K R hR hRt c hc
    (fun r => ENNReal.ofReal (r : ℝ) * ENNReal.ofReal d *
      polarAngularEnergy K nu z₀ B.val s r)
  · exact hsfinite
  · intro r hrR
    have hle : (r : ℝ) ≤ collarBaseRadius K := hrR.le
    let M : ℝ := ∫ z : TubeAngle, actualEnergy K nu z₀ B.val
      (radialMeridianCircleMap K (r : ℝ) r.property.1 r.property.2
        (AddCircle.homeomorphCircle' s) (AddCircle.homeomorphCircle' z))
      ∂AddCircle.haarAddCircle
    have hbound : P ^ 2 ≤ C * (r : ℝ) ^ 2 * M :=
      original_period_sq_le_angular_energy K hnu z₀ A hA hreg hflat b p B ell hell
        (r : ℝ) r.property.1 hle (AddCircle.homeomorphCircle' s)
    have hdiv : P ^ 2 / C ≤ (r : ℝ) ^ 2 * M := by
      apply (div_le_iff₀ hC).2
      calc
        P ^ 2 ≤ C * (r : ℝ) ^ 2 * M := hbound
        _ = ((r : ℝ) ^ 2 * M) * C := by ring
    have hw : c * (r : ℝ)⁻¹ ≤ (r : ℝ) * d * M := by
      apply (mul_le_mul_iff_left₀ r.property.1).mp
      calc
        (c * (r : ℝ)⁻¹) * (r : ℝ) = c := by
          rw [mul_assoc, inv_mul_cancel₀ r.property.1.ne', mul_one]
        _ ≤ ((r : ℝ) ^ 2 * M) * d := mul_le_mul_of_nonneg_right hdiv hd.le
        _ = ((r : ℝ) * d * M) * (r : ℝ) := by ring
    have hM : ENNReal.ofReal M = polarAngularEnergy K nu z₀ B.val s r :=
      (polarAngularEnergy_eq_ofReal_integral K hnu.ne' z₀ B.val s r).symm
    calc
      ENNReal.ofReal (c * (r : ℝ)⁻¹) ≤
          ENNReal.ofReal ((r : ℝ) * d * M) := ENNReal.ofReal_le_ofReal hw
      _ = ENNReal.ofReal (r : ℝ) * ENNReal.ofReal d *
          polarAngularEnergy K nu z₀ B.val s r := by
        rw [ENNReal.ofReal_mul (mul_nonneg r.property.1.le hd.le),
          ENNReal.ofReal_mul r.property.1.le, hM]

end KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero
