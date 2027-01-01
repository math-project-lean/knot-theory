import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! C0306-312 / IF02. Actual positive chart coefficient change of variables.
Source-first prefix; full native-density/top-form/partition field matching is
not yet claimed. No CoV equality is accepted as an input assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.IF02
open IF01

/-- Actual local chart diffeomorphism, with literal differential and
orientation. These are geometric regularity data, not integral laws. -/
structure PositiveChartChange (d : ℕ) where
  chart : OpenPartialHomeomorph (Coordinates d) (Coordinates d)
  derivative : Coordinates d → Coordinates d →L[ℝ] Coordinates d
  hasDerivative : ∀ x ∈ chart.source, HasFDerivAt chart (derivative x) x
  derivative_continuous : ContinuousOn derivative chart.source
  forward_c1 : ContDiffOn ℝ 1 chart chart.source
  inverse_c1 : ContDiffOn ℝ 1 chart.symm chart.target
  positive : ∀ x ∈ chart.source, 0 < (derivative x).det

def PositiveChartChange.jacobian {d : ℕ} (T : PositiveChartChange d)
    (x : Coordinates d) : ℝ := (T.derivative x).det

def PositiveChartChange.pullbackCoefficient {d : ℕ} (T : PositiveChartChange d)
    (a : Coordinates d → ℂ) (x : Coordinates d) : ℂ :=
  T.jacobian x • a (T.chart x)

theorem PositiveChartChange.compact_image {d : ℕ} (T : PositiveChartChange d)
    (K : Set (Coordinates d)) (hK : IsCompact K) (hKs : K ⊆ T.chart.source) :
    IsCompact (T.chart '' K) :=
  hK.image_of_continuousOn (T.chart.continuousOn.mono hKs)

/-- Positive orientation removes absolute determinant only on the actual
source set, never globally on arbitrary extensions of a chart. -/
theorem PositiveChartChange.integral_compact_image {d : ℕ} (T : PositiveChartChange d)
    (K : Set (Coordinates d)) (hK : IsCompact K) (hKs : K ⊆ T.chart.source)
    (a : Coordinates d → ℂ) :
    (∫ y in T.chart '' K, a y ∂volume) =
      ∫ x in K, T.pullbackCoefficient a x ∂volume := by
  have hder : ∀ x ∈ K, HasFDerivWithinAt T.chart (T.derivative x) K x :=
    fun x hx => (T.hasDerivative x (hKs hx)).hasFDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume hK.measurableSet hder (T.chart.injOn.mono hKs) a
  rw [hcov]
  apply MeasureTheory.setIntegral_congr_fun hK.measurableSet
  intro x hx
  change |(T.derivative x).det| • a (T.chart x) =
    (T.derivative x).det • a (T.chart x)
  rw [abs_of_pos (T.positive x (hKs hx))]

/-- Compact target coefficient integrability is generated, independently
of the optional total-integral convention in the retained CoV theorem. -/
theorem PositiveChartChange.image_coefficient_integrable {d : ℕ}
    (T : PositiveChartChange d) (K : Set (Coordinates d)) (hK : IsCompact K)
    (hKs : K ⊆ T.chart.source) (a : Coordinates d → ℂ) (ha : Continuous a) :
    IntegrableOn a (T.chart '' K) volume :=
  ContinuousOn.integrableOn_compact (T.compact_image K hK hKs) ha.continuousOn

/-- Same density coefficient after pullback: Jacobian and target density
multiply once, with no extra orientation sign or absolute-value change. -/
def PositiveChartChange.pullbackDensity {d : ℕ} (T : PositiveChartChange d)
    (ρ : Coordinates d → ℝ) (x : Coordinates d) : ℝ :=
  T.jacobian x * ρ (T.chart x)

theorem PositiveChartChange.pullback_density_coefficient {d : ℕ}
    (T : PositiveChartChange d) (ρ : Coordinates d → ℝ)
    (a : Coordinates d → ℂ) (x : Coordinates d) :
    T.pullbackCoefficient (fun y => ρ y • a y) x =
      T.pullbackDensity ρ x • a (T.chart x) := by
  exact (mul_smul (T.jacobian x) (ρ (T.chart x)) (a (T.chart x))).symm

theorem PositiveChartChange.density_integral_compact_image {d : ℕ}
    (T : PositiveChartChange d) (K : Set (Coordinates d)) (hK : IsCompact K)
    (hKs : K ⊆ T.chart.source) (ρ : Coordinates d → ℝ) (a : Coordinates d → ℂ) :
    (∫ y in T.chart '' K, ρ y • a y ∂volume) =
      ∫ x in K, T.pullbackDensity ρ x • a (T.chart x) ∂volume := by
  rw [T.integral_compact_image K hK hKs (fun y => ρ y • a y)]
  congr 1
  funext x
  exact T.pullback_density_coefficient ρ a x

/-- Actual IF01 consumption: ANY small-mesh target partition has the
chart-changed coefficient integral as its unique limiting value. -/
theorem PositiveChartChange.target_partitions_limit {d : ℕ}
    (T : PositiveChartChange d) (K : Set (Coordinates d)) (hK : IsCompact K)
    (hKs : K ⊆ T.chart.source) (a : Coordinates d → ℂ) (ha : Continuous a)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (P : ∀ n, ChartPartition (T.chart '' K) (ι n)) (mesh : ℕ → ℝ)
    (hm : ∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n)
    (ht : Tendsto mesh atTop (nhds 0)) :
    Tendsto (fun n => ‖(∫ x in K, T.pullbackCoefficient a x ∂volume) -
      ((P n).coefficients a).sum (volume.restrict (T.chart '' K))‖)
      atTop (nhds 0) := by
  rw [← T.integral_compact_image K hK hKs a]
  exact actualIF01Data.arbitraryPartitionLimit d (T.chart '' K)
    (T.compact_image K hK hKs) a ha ι P mesh hm ht

#print axioms PositiveChartChange.integral_compact_image
#print axioms PositiveChartChange.density_integral_compact_image
#print axioms PositiveChartChange.target_partitions_limit

/-- The genuine real-linear scalar-to-complex map used to turn the
oriented determinant alternating form into a complex top form. -/
def scalarLinear (a : ℂ) : ℝ →ₗ[ℝ] ℂ where
  toFun := fun r => r • a
  map_add' := fun r s => add_smul r s a
  map_smul' := by intro r s; exact mul_smul r s a

/-- A genuine alternating d-form, not a symbolic top-degree label. -/
def coefficientTopForm (d : ℕ) (a : ℂ) :
    (Coordinates d) [⋀^Fin d]→ₗ[ℝ] ℂ :=
  (scalarLinear a).compAlternatingMap (Pi.basisFun ℝ (Fin d)).det

theorem coefficientTopForm_on_positive_basis (d : ℕ) (a : ℂ) :
    coefficientTopForm d a (Pi.basisFun ℝ (Fin d)) = a := by
  change (Pi.basisFun ℝ (Fin d)).det (Pi.basisFun ℝ (Fin d)) • a = a
  rw [Module.Basis.det_self, one_smul]

/-- Every slot uses the SAME actual derivative A; its determinant is
exactly the coefficient multiplier, with no missing permutation/factor. -/
theorem coefficientTopForm_comp_derivative (d : ℕ) (a : ℂ)
    (A : Coordinates d →L[ℝ] Coordinates d) (v : Fin d → Coordinates d) :
    coefficientTopForm d a (fun i => A (v i)) =
      A.det • coefficientTopForm d a v := by
  change (Pi.basisFun ℝ (Fin d)).det (A.toLinearMap ∘ v) • a =
    A.det • ((Pi.basisFun ℝ (Fin d)).det v • a)
  rw [Module.Basis.det_comp]
  exact mul_smul _ _ _

/-- Literal coefficient readback of the chart-pulled top form. -/
theorem PositiveChartChange.top_form_coefficient {d : ℕ}
    (T : PositiveChartChange d) (a : Coordinates d → ℂ) (x : Coordinates d) :
    coefficientTopForm d (a (T.chart x))
      (fun i => T.derivative x (Pi.basisFun ℝ (Fin d) i)) =
      T.pullbackCoefficient a x := by
  rw [coefficientTopForm_comp_derivative, coefficientTopForm_on_positive_basis]
  rfl

/-- The SAME top form and positive density multiplier give the coefficient
used by the proved integral equation, rather than a different integrand. -/
theorem PositiveChartChange.density_top_form_coefficient {d : ℕ}
    (T : PositiveChartChange d) (ρ : Coordinates d → ℝ)
    (a : Coordinates d → ℂ) (x : Coordinates d) :
    coefficientTopForm d (ρ (T.chart x) • a (T.chart x))
      (fun i => T.derivative x (Pi.basisFun ℝ (Fin d) i)) =
      T.pullbackDensity ρ x • a (T.chart x) := by
  rw [T.top_form_coefficient (fun y => ρ y • a y) x]
  exact T.pullback_density_coefficient ρ a x

#print axioms coefficientTopForm_comp_derivative
#print axioms PositiveChartChange.top_form_coefficient
#print axioms PositiveChartChange.density_top_form_coefficient


/-- Local-chart variant of IF01: only continuity on the actual compact set
is required. It uses IF01 coefficient steps and integral-error theorem. -/
theorem local_chart_partitions_converge
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (K : Set X) (hK : IsCompact K)
    (f : X → ℂ) (hf : ContinuousOn f K)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (P : ∀ n, ChartPartition K (ι n)) (mesh : ℕ → ℝ)
    (hmesh : ∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n)
    (hlim : Tendsto mesh atTop (nhds 0)) :
    Tendsto (fun n => ‖(∫ x in K, f x ∂μ) -
      ((P n).coefficients f).sum (μ.restrict K)‖) atTop (nhds 0) := by
  haveI : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  have hint : Integrable f (μ.restrict K) :=
    ContinuousOn.integrableOn_compact hK hf
  have huc := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hf)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let M : ℝ := (μ.restrict K).real Set.univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hden : 0 < M + 1 := by linarith
  have he : 0 < ε / (M + 1) := div_pos hε hden
  obtain ⟨δ, hδ, hcontrol⟩ := huc (ε / (M + 1)) he
  have hm : ∀ᶠ n in atTop, mesh n < δ := hlim.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hm
  refine ⟨N, ?_⟩
  intro n hn
  have herr : ∀ᵐ x ∂μ.restrict K,
      ‖f x - ((P n).coefficients f).step x‖ ≤ ε / (M + 1) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    obtain ⟨i, hi, _⟩ := (P n).unique_cover x hx
    rw [(P n).step_at f hi]
    have hc := hcontrol x hx ((P n).tag i) ((P n).tag_mem i)
      ((hmesh n i x hi).trans (hN n hn).le)
    simpa only [dist_eq_norm] using hc
  have hb := ((P n).coefficients f).integral_error (μ.restrict K)
    f hint (ε / (M + 1)) herr
  have hstrict : (ε / (M + 1)) * M < ε := by
    have hid : ε / (M + 1) * (M + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
    nlinarith
  have hout := hb.trans_lt hstrict
  simpa only [Real.dist_eq, sub_zero, abs_norm] using hout


#print axioms local_chart_partitions_converge

theorem PositiveChartChange.pullbackCoefficient_continuousOn {d : ℕ}
    (T : PositiveChartChange d) (a : Coordinates d → ℂ) (ha : Continuous a) :
    ContinuousOn (T.pullbackCoefficient a) T.chart.source := by
  exact (ContinuousLinearMap.continuous_det.comp_continuousOn
    T.derivative_continuous).smul (ha.comp_continuousOn T.chart.continuousOn)

/-- Arbitrary SOURCE partitions, independent of target partitions, converge
to the target chart integral. Only local C1 chart regularity is used. -/
theorem PositiveChartChange.source_partitions_limit {d : ℕ}
    (T : PositiveChartChange d) (K : Set (Coordinates d)) (hK : IsCompact K)
    (hKs : K ⊆ T.chart.source) (a : Coordinates d → ℂ) (ha : Continuous a)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (P : ∀ n, ChartPartition K (ι n)) (mesh : ℕ → ℝ)
    (hm : ∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n)
    (ht : Tendsto mesh atTop (nhds 0)) :
    Tendsto (fun n => ‖(∫ y in T.chart '' K, a y ∂volume) -
      ((P n).coefficients (T.pullbackCoefficient a)).sum (volume.restrict K)‖)
      atTop (nhds 0) := by
  rw [T.integral_compact_image K hK hKs a]
  exact local_chart_partitions_converge volume K hK (T.pullbackCoefficient a)
    ((T.pullbackCoefficient_continuousOn a ha).mono hKs) P mesh hm ht

/-- Literal positive metric Gram density, with no asserted covariance. -/
def gramDensity {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) : ℝ := Real.sqrt G.det

def gramNNRealDensity {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) : NNReal :=
  ⟨gramDensity G, Real.sqrt_nonneg _⟩

/-- BOTH-slot metric pullback. Its square-root determinant is calculated,
not supplied as a transformation axiom for a replacement density. -/
theorem gramDensity_pullback (d : ℕ) (A G : Matrix (Fin d) (Fin d) ℝ) :
    gramDensity (A.transpose * G * A) = |A.det| * gramDensity G := by
  unfold gramDensity
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have he : A.det * G.det * A.det = A.det ^ 2 * G.det := by ring
  rw [he, Real.sqrt_mul (sq_nonneg A.det), Real.sqrt_sq_eq_abs]

theorem gramDensity_positive (d : ℕ) (G : Matrix (Fin d) (Fin d) ℝ)
    (hG : G.PosDef) : 0 < gramDensity G :=
  Real.sqrt_pos.mpr hG.det_pos

theorem gramDensity_positive_pullback (d : ℕ) (A G : Matrix (Fin d) (Fin d) ℝ)
    (hA : 0 < A.det) :
    gramDensity (A.transpose * G * A) = A.det * gramDensity G := by
  rw [gramDensity_pullback, abs_of_pos hA]

/-- Native chart measure is literally the SAME coordinate volume weighted
by the actual nonnegative density, not an unrelated measure symbol. -/
def densityMeasure (d : ℕ) (ρ : Coordinates d → NNReal) : Measure (Coordinates d) :=
  volume.withDensity (fun x => (ρ x : ENNReal))

theorem densityMeasure_integral (d : ℕ) (ρ : Coordinates d → NNReal)
    (hρ : Measurable ρ) (K : Set (Coordinates d)) (hK : MeasurableSet K)
    (a : Coordinates d → ℂ) :
    (∫ x in K, a x ∂densityMeasure d ρ) = ∫ x in K, (ρ x : ℝ) • a x ∂volume := by
  exact setIntegral_withDensity_eq_setIntegral_smul hρ a hK

/-- Actual metric density instance of the preceding native measure law. -/
theorem gramDensityMeasure_integral (d : ℕ)
    (G : Coordinates d → Matrix (Fin d) (Fin d) ℝ)
    (hG : Measurable (fun x => gramNNRealDensity (G x)))
    (K : Set (Coordinates d)) (hK : MeasurableSet K) (a : Coordinates d → ℂ) :
    (∫ x in K, a x ∂densityMeasure d (fun x => gramNNRealDensity (G x))) =
      ∫ x in K, gramDensity (G x) • a x ∂volume :=
  densityMeasure_integral d (fun x => gramNNRealDensity (G x)) hG K hK a

#print axioms PositiveChartChange.source_partitions_limit
#print axioms gramDensity_pullback
#print axioms gramDensityMeasure_integral


/-- Forgetting continuity preserves the actual two-slot bilinear tensor. -/
def tensorBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : LinearMap.BilinForm ℝ E where
  toFun := fun v => (B v).toLinearMap
  map_add' := by intro v w; ext z; simp
  map_smul' := by intro r v; ext z; simp

@[simp] theorem tensorBilin_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : tensorBilin B v w = B v w := rfl

section SameNativeMetric
universe u
variable {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (L : NativeAtlasLaws A) (g : NativeMetricData A)

def nativeBasis := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis

def nativeTensorGram (i : A.Chart) (x : A.Model) : Matrix (Fin A.dimension) (Fin A.dimension) ℝ :=
  LinearMap.BilinForm.toMatrix (nativeBasis A) (tensorBilin (g.tensor i x))

def nativeDerivativeMatrix (a : A.Arrow) (x : A.Model) :
    Matrix (Fin A.dimension) (Fin A.dimension) ℝ :=
  LinearMap.toMatrix (nativeBasis A) (nativeBasis A) (A.derivative a x).toLinearEquiv.toLinearMap

/-- The actual native metric's both-slot law, evaluated in its actual
Euclidean basis. No replacement metric or density covariance is input. -/
theorem native_tensor_gram_covariance (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) :
    nativeTensorGram A g (A.sourceChart a) x =
      (nativeDerivativeMatrix A a x).transpose *
        nativeTensorGram A g (A.targetChart a) (A.arrow a x) *
        nativeDerivativeMatrix A a x := by
  have hB : tensorBilin (g.tensor (A.sourceChart a) x) =
      (tensorBilin (g.tensor (A.targetChart a) (A.arrow a x))).comp
        (A.derivative a x).toLinearEquiv.toLinearMap
        (A.derivative a x).toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact (g.arrow_covariant a x hx v w).symm
  unfold nativeTensorGram nativeDerivativeMatrix
  rw [hB]
  exact LinearMap.BilinForm.toMatrix_comp (nativeBasis A) (nativeBasis A) _ _ _

def nativeMetricDensity (i : A.Chart) (x : A.Model) : ℝ :=
  gramDensity (nativeTensorGram A g i x)

include L in
/-- SAME native sqrt(det Gram) density transforms by the SAME actual
positive derivative determinant, obtained from metric and orientation laws. -/
theorem native_metric_density_covariance (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) :
    nativeMetricDensity A g (A.sourceChart a) x =
      (A.derivative a x).toContinuousLinearMap.det *
        nativeMetricDensity A g (A.targetChart a) (A.arrow a x) := by
  unfold nativeMetricDensity
  rw [native_tensor_gram_covariance A g a x hx, gramDensity_pullback]
  unfold nativeDerivativeMatrix
  rw [LinearMap.det_toMatrix, abs_of_pos (L.arrow_orientation a x hx)]
  rfl

include L in
/-- Injectivity is derived from the actual inverse-arrow law. -/
theorem native_arrow_injOn (a : A.Arrow) : Set.InjOn (A.arrow a) (A.arrowDomain a) := by
  intro x hx y hy hxy
  have h := congrArg (A.arrow (L.inverse a)) hxy
  rw [L.inverse_apply a x hx, L.inverse_apply a y hy] at h
  exact h

include L in
/-- Native coefficient CoV takes place DIRECTLY on A.Model (Euclidean
space), not by falsely identifying it with IF01's Pi-norm coordinates. -/
theorem native_positive_integral_image (a : A.Arrow) (K : Set A.Model)
    (hK : IsCompact K) (hKs : K ⊆ A.arrowDomain a) (f : A.Model → ℂ) :
    (∫ y in A.arrow a '' K, f y ∂volume) =
      ∫ x in K, (A.derivative a x).toContinuousLinearMap.det • f (A.arrow a x) ∂volume := by
  have hdiff := (A.arrow_smooth a).differentiableOn (by norm_num)
  have hd : ∀ x ∈ K, HasFDerivWithinAt (A.arrow a)
      (A.derivative a x).toContinuousLinearMap K x := by
    intro x hx
    have h := (hdiff x (hKs hx)).hasFDerivWithinAt
    rw [← A.derivative_eq a x (hKs hx)] at h
    exact h.mono hKs
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hK.measurableSet hd ((native_arrow_injOn A L a).mono hKs) f]
  apply MeasureTheory.setIntegral_congr_fun hK.measurableSet
  intro x hx
  change |(A.derivative a x).toContinuousLinearMap.det| • f (A.arrow a x) =
    (A.derivative a x).toContinuousLinearMap.det • f (A.arrow a x)
  have hp : 0 < (A.derivative a x).toContinuousLinearMap.det := L.arrow_orientation a x (hKs hx)
  rw [abs_of_pos hp]

include L in
/-- Actual native density-weighted coefficient integral, using the same
tensor in both charts and the actual atlas arrow, not a free rho alias. -/
theorem native_metric_coefficient_integral (a : A.Arrow) (K : Set A.Model)
    (hK : IsCompact K) (hKs : K ⊆ A.arrowDomain a) (f : A.Model → ℂ) :
    (∫ y in A.arrow a '' K, nativeMetricDensity A g (A.targetChart a) y • f y ∂volume) =
      ∫ x in K, nativeMetricDensity A g (A.sourceChart a) x • f (A.arrow a x) ∂volume := by
  rw [native_positive_integral_image A L a K hK hKs
    (fun y => nativeMetricDensity A g (A.targetChart a) y • f y)]
  apply MeasureTheory.setIntegral_congr_fun hK.measurableSet
  intro x hx
  change (A.derivative a x).toContinuousLinearMap.det •
    (nativeMetricDensity A g (A.targetChart a) (A.arrow a x) • f (A.arrow a x)) =
    nativeMetricDensity A g (A.sourceChart a) x • f (A.arrow a x)
  rw [native_metric_density_covariance A L g a x (hKs hx)]
  exact (mul_smul _ _ _).symm
end SameNativeMetric

#print axioms native_tensor_gram_covariance
#print axioms native_metric_density_covariance
#print axioms native_positive_integral_image
#print axioms native_metric_coefficient_integral


section SameNativeMeasure
universe u
variable {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (L : NativeAtlasLaws A) (g : NativeMetricData A)

theorem nativeTensorGram_continuousOn (i : A.Chart) :
    ContinuousOn (nativeTensorGram A g i) (A.domain i) := by
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro k
  have h : ContinuousOn (fun x => g.tensor i x (nativeBasis A j) (nativeBasis A k)) (A.domain i) :=
    ((g.smooth i).continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  simpa only [nativeTensorGram, LinearMap.BilinForm.toMatrix_apply, tensorBilin_apply] using h

theorem nativeMetricDensity_continuousOn (i : A.Chart) :
    ContinuousOn (nativeMetricDensity A g i) (A.domain i) := by
  have hdet : Continuous (fun B : Matrix (Fin A.dimension) (Fin A.dimension) ℝ => B.det) :=
    continuous_id.matrix_det
  exact Real.continuous_sqrt.comp_continuousOn
    (hdet.comp_continuousOn (nativeTensorGram_continuousOn A g i))

def nativeMetricNNRealDensity (i : A.Chart) (x : A.Model) : NNReal :=
  ⟨nativeMetricDensity A g i x, Real.sqrt_nonneg _⟩

theorem nativeMetricNNRealDensity_continuousOn (i : A.Chart) :
    ContinuousOn (nativeMetricNNRealDensity A g i) (A.domain i) := by
  have he : nativeMetricNNRealDensity A g i =
      fun x => Real.toNNReal (nativeMetricDensity A g i x) := by
    funext x
    apply Subtype.ext
    simp [nativeMetricNNRealDensity, nativeMetricDensity, gramDensity]
  rw [he]
  exact continuous_real_toNNReal.comp_continuousOn (nativeMetricDensity_continuousOn A g i)

/-- The actual native metric measure in a full uniformizer. -/
def nativeMetricMeasure (i : A.Chart) : Measure A.Model :=
  volume.withDensity (fun x => (nativeMetricNNRealDensity A g i x : ENNReal))

theorem nativeMetricMeasure_integral (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKs : K ⊆ A.domain i) (f : A.Model → ℂ) :
    (∫ x in K, f x ∂nativeMetricMeasure A g i) =
      ∫ x in K, nativeMetricDensity A g i x • f x ∂volume := by
  have hc := (nativeMetricNNRealDensity_continuousOn A g i).mono hKs
  have hm := hc.aemeasurable (μ := volume) hK.measurableSet
  exact setIntegral_withDensity_eq_setIntegral_smul₀' K hm f

include L in
/-- Both measures are built from the SAME actual NativeMetricData. The
arrow integral law follows from the already proved native metric equation. -/
theorem native_metric_measure_integral_image (a : A.Arrow) (K : Set A.Model)
    (hK : IsCompact K) (hKs : K ⊆ A.arrowDomain a) (f : A.Model → ℂ) :
    (∫ y in A.arrow a '' K, f y ∂nativeMetricMeasure A g (A.targetChart a)) =
      ∫ x in K, f (A.arrow a x) ∂nativeMetricMeasure A g (A.sourceChart a) := by
  have hI : IsCompact (A.arrow a '' K) :=
    hK.image_of_continuousOn ((A.arrow_smooth a).continuousOn.mono hKs)
  have hIs : A.arrow a '' K ⊆ A.domain (A.targetChart a) := by
    rintro y ⟨x, hx, rfl⟩
    exact A.arrow_mem a x (hKs hx)
  rw [nativeMetricMeasure_integral A g (A.targetChart a) _ hI hIs f,
    nativeMetricMeasure_integral A g (A.sourceChart a) K hK
      (hKs.trans (A.arrowDomain_subset a)) (fun x => f (A.arrow a x))]
  exact native_metric_coefficient_integral A L g a K hK hKs f

/-- Actual compact smooth/continuous coefficients have finite weighted
integrals, so the preceding equality is not relying on a junk integral. -/
theorem native_metric_coefficient_integrable (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKs : K ⊆ A.domain i) (f : A.Model → ℂ) (hf : Continuous f) :
    IntegrableOn (fun x => nativeMetricDensity A g i x • f x) K volume :=
  ContinuousOn.integrableOn_compact hK
    (((nativeMetricDensity_continuousOn A g i).mono hKs).smul hf.continuousOn)
end SameNativeMeasure

#print axioms nativeMetricMeasure_integral
#print axioms native_metric_measure_integral_image
#print axioms native_metric_coefficient_integrable


section ActualNativeTopForm
universe u
variable {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (L : NativeAtlasLaws A) (g : NativeMetricData A)

def nativeCoefficientTopForm (a : ℂ) : A.Model [⋀^Fin A.dimension]→ₗ[ℝ] ℂ :=
  (scalarLinear a).compAlternatingMap (nativeBasis A).det

theorem native_top_form_derivative_coefficient (a : A.Arrow) (x : A.Model) (c : ℂ) :
    nativeCoefficientTopForm A c (fun i => A.derivative a x (nativeBasis A i)) =
      (A.derivative a x).toContinuousLinearMap.det • c := by
  change (nativeBasis A).det
    ((A.derivative a x).toLinearEquiv.toLinearMap ∘ nativeBasis A) • c = _
  simp only [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rfl

include L in
/-- SAME native top form, SAME native metric density, SAME actual arrow. -/
theorem native_metric_top_form_coefficient (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) (f : A.Model → ℂ) :
    nativeCoefficientTopForm A
      (nativeMetricDensity A g (A.targetChart a) (A.arrow a x) • f (A.arrow a x))
      (fun i => A.derivative a x (nativeBasis A i)) =
      nativeMetricDensity A g (A.sourceChart a) x • f (A.arrow a x) := by
  rw [native_top_form_derivative_coefficient,
    native_metric_density_covariance A L g a x hx]
  exact (mul_smul _ _ _).symm
end ActualNativeTopForm

#print axioms native_top_form_derivative_coefficient
#print axioms native_metric_top_form_coefficient


section SameNativePartition
universe u
variable {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (L : NativeAtlasLaws A) (g : NativeMetricData A)

include L in
/-- Arbitrary mesh-small partitions on the ACTUAL native Euclidean
uniformizer, with SAME metric density, recover the other chart's integral. -/
theorem native_source_partitions_limit (a : A.Arrow) (K : Set A.Model)
    (hK : IsCompact K) (hKs : K ⊆ A.arrowDomain a) (f : A.Model → ℂ) (hf : Continuous f)
    (N : ℕ → ℕ) (P : ∀ n, ChartPartition K (Fin (N n))) (mesh : ℕ → ℝ)
    (hm : ∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n)
    (ht : Tendsto mesh atTop (nhds 0)) :
    Tendsto (fun n => ‖(∫ y in A.arrow a '' K, f y
      ∂nativeMetricMeasure A g (A.targetChart a)) -
      ((P n).coefficients (fun x => nativeMetricDensity A g (A.sourceChart a) x •
        f (A.arrow a x))).sum (volume.restrict K)‖) atTop (nhds 0) := by
  rw [native_metric_measure_integral_image A L g a K hK hKs f,
    nativeMetricMeasure_integral A g (A.sourceChart a) K hK
      (hKs.trans (A.arrowDomain_subset a)) (fun x => f (A.arrow a x))]
  apply local_chart_partitions_converge volume K hK _ _ P mesh hm ht
  exact ((nativeMetricDensity_continuousOn A g (A.sourceChart a)).mono
    (hKs.trans (A.arrowDomain_subset a))).smul
      (hf.comp_continuousOn ((A.arrow_smooth a).continuousOn.mono hKs))
end SameNativePartition

#print axioms native_source_partitions_limit



/-- Reconstruction of an ARBITRARY actual complex top form from its
basis coefficient. Both real components use the proved determinant
universal property; no reconstruction law is assumed as input. -/
theorem complex_top_form_evaluation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d : ℕ) (b : Module.Basis (Fin d) ℝ E) (form : E [⋀^Fin d]→ₗ[ℝ] ℂ)
    (v : Fin d → E) : form v = b.det v • form b := by
  have hr := congrArg (fun α : E [⋀^Fin d]→ₗ[ℝ] ℝ => α v)
    (AlternatingMap.eq_smul_basis_det b (Complex.reCLM.toLinearMap.compAlternatingMap form))
  have hi := congrArg (fun α : E [⋀^Fin d]→ₗ[ℝ] ℝ => α v)
    (AlternatingMap.eq_smul_basis_det b (Complex.imCLM.toLinearMap.compAlternatingMap form))
  apply Complex.ext
  · simpa [mul_comm] using hr
  · simpa [mul_comm] using hi

/-- The derivative-slot determinant law now applies to the original form,
not just a specially manufactured determinant form. -/
theorem arbitrary_complex_top_form_derivative {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d : ℕ) (b : Module.Basis (Fin d) ℝ E) (form : E [⋀^Fin d]→ₗ[ℝ] ℂ)
    (D : E →ₗ[ℝ] E) : form (D ∘ b) = LinearMap.det D • form b := by
  rw [complex_top_form_evaluation d b form (D ∘ b), Module.Basis.det_comp,
    Module.Basis.det_self, mul_one]

section OriginalNativeTopForm
universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)

theorem original_native_top_form_coefficient (a : A.Arrow) (x : A.Model)
    (form : A.Model [⋀^Fin A.dimension]→ₗ[ℝ] ℂ) :
    form (fun i => A.derivative a x (nativeBasis A i)) =
      (A.derivative a x).toContinuousLinearMap.det • form (nativeBasis A) := by
  have h := arbitrary_complex_top_form_derivative A.dimension (nativeBasis A) form
    (A.derivative a x).toLinearEquiv.toLinearMap
  exact h
end OriginalNativeTopForm

#print axioms complex_top_form_evaluation
#print axioms original_native_top_form_coefficient

end KnotHolonomy.ContractRevision20261117.SourceForward0306.IF02
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open IF01 IF02
universe u

/-- C0306-312 return contract. All equations are proved constructions,
not imported assumptions; native objects are the existing shared schemas. -/
structure IF02Data where
  positiveIntegral : ∀ d (T : PositiveChartChange d) K, IsCompact K → K ⊆ T.chart.source →
    ∀ a : Coordinates d → ℂ,
    (∫ y in T.chart '' K, a y ∂volume) = ∫ x in K, T.pullbackCoefficient a x ∂volume
  topFormReadback : ∀ d (T : PositiveChartChange d) (a : Coordinates d → ℂ) x,
    coefficientTopForm d (a (T.chart x))
      (fun i => T.derivative x (Pi.basisFun ℝ (Fin d) i)) = T.pullbackCoefficient a x
  sourcePartitionLimit : ∀ d (T : PositiveChartChange d) K, IsCompact K → K ⊆ T.chart.source →
    ∀ (a : Coordinates d → ℂ), Continuous a → ∀ (N : ℕ → ℕ)
      (P : ∀ n, ChartPartition K (Fin (N n))) (mesh : ℕ → ℝ),
    (∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n) →
    Tendsto mesh atTop (nhds 0) →
    Tendsto (fun n => ‖(∫ y in T.chart '' K, a y ∂volume) -
      ((P n).coefficients (T.pullbackCoefficient a)).sum (volume.restrict K)‖) atTop (nhds 0)
  targetPartitionLimit : ∀ d (T : PositiveChartChange d) K, IsCompact K → K ⊆ T.chart.source →
    ∀ (a : Coordinates d → ℂ), Continuous a → ∀ (N : ℕ → ℕ)
      (P : ∀ n, ChartPartition (T.chart '' K) (Fin (N n))) (mesh : ℕ → ℝ),
    (∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n) →
    Tendsto mesh atTop (nhds 0) →
    Tendsto (fun n => ‖(∫ x in K, T.pullbackCoefficient a x ∂volume) -
      ((P n).coefficients a).sum (volume.restrict (T.chart '' K))‖) atTop (nhds 0)
  nativeDensity : ∀ (M : Type u) [TopologicalSpace M] (A : NativeAtlasData M)
    (L : NativeAtlasLaws A) (g : NativeMetricData A) a x, x ∈ A.arrowDomain a →
    nativeMetricDensity A g (A.sourceChart a) x =
      (A.derivative a x).toContinuousLinearMap.det * nativeMetricDensity A g (A.targetChart a) (A.arrow a x)
  nativeTopForm : ∀ (M : Type u) [TopologicalSpace M] (A : NativeAtlasData M)
    (L : NativeAtlasLaws A) (g : NativeMetricData A) a x, x ∈ A.arrowDomain a →
    ∀ f : A.Model → ℂ,
    nativeCoefficientTopForm A
      (nativeMetricDensity A g (A.targetChart a) (A.arrow a x) • f (A.arrow a x))
      (fun i => A.derivative a x (nativeBasis A i)) =
      nativeMetricDensity A g (A.sourceChart a) x • f (A.arrow a x)
  nativeMeasureIntegral : ∀ (M : Type u) [TopologicalSpace M] (A : NativeAtlasData M)
    (L : NativeAtlasLaws A) (g : NativeMetricData A) a K, IsCompact K → K ⊆ A.arrowDomain a →
    ∀ f : A.Model → ℂ,
    (∫ y in A.arrow a '' K, f y ∂nativeMetricMeasure A g (A.targetChart a)) =
      ∫ x in K, f (A.arrow a x) ∂nativeMetricMeasure A g (A.sourceChart a)
  originalNativeTopForm : ∀ (M : Type u) [TopologicalSpace M] (A : NativeAtlasData M) a x
    (form : A.Model [⋀^Fin A.dimension]→ₗ[ℝ] ℂ),
    form (fun i => A.derivative a x (nativeBasis A i)) =
      (A.derivative a x).toContinuousLinearMap.det • form (nativeBasis A)
  nativeSourcePartition : ∀ (M : Type u) [TopologicalSpace M] (A : NativeAtlasData M)
    (L : NativeAtlasLaws A) (g : NativeMetricData A) a K, IsCompact K → K ⊆ A.arrowDomain a →
    ∀ (f : A.Model → ℂ), Continuous f → ∀ (N : ℕ → ℕ)
      (P : ∀ n, ChartPartition K (Fin (N n))) (mesh : ℕ → ℝ),
    (∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n) →
    Tendsto mesh atTop (nhds 0) →
    Tendsto (fun n => ‖(∫ y in A.arrow a '' K, f y
      ∂nativeMetricMeasure A g (A.targetChart a)) -
      ((P n).coefficients (fun x => nativeMetricDensity A g (A.sourceChart a) x •
        f (A.arrow a x))).sum (volume.restrict K)‖) atTop (nhds 0)
  nativeIntegrability : ∀ (M : Type u) [TopologicalSpace M] (A : NativeAtlasData M)
    (g : NativeMetricData A) i K, IsCompact K → K ⊆ A.domain i →
    ∀ f : A.Model → ℂ, Continuous f →
    IntegrableOn (fun x => nativeMetricDensity A g i x • f x) K volume

def actualIF02Data : IF02Data.{u} where
  positiveIntegral := fun _ T => T.integral_compact_image
  topFormReadback := fun _ T => T.top_form_coefficient
  sourcePartitionLimit := fun _ T K hK hKs a ha N P mesh hm ht =>
    T.source_partitions_limit K hK hKs a ha (fun n => Fin (N n)) P mesh hm ht
  targetPartitionLimit := fun _ T K hK hKs a ha N P mesh hm ht =>
    T.target_partitions_limit K hK hKs a ha (fun n => Fin (N n)) P mesh hm ht
  nativeDensity := fun _ _ A L g => native_metric_density_covariance A L g
  nativeTopForm := fun _ _ A L g => native_metric_top_form_coefficient A L g
  nativeMeasureIntegral := fun _ _ A L g => native_metric_measure_integral_image A L g
  originalNativeTopForm := fun _ _ A => original_native_top_form_coefficient A
  nativeSourcePartition := fun _ _ A L g => native_source_partitions_limit A L g
  nativeIntegrability := fun _ _ A g => native_metric_coefficient_integrable A g

/-- Returned-data consumption uses the literal existing native atlas and
metric schemas, not a replacement carrier or a physical index hypothesis. -/
theorem actualIF02Data_native_consumer {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (L : NativeAtlasLaws A) (g : NativeMetricData A)
    (a : A.Arrow) (K : Set A.Model) (hK : IsCompact K) (hKs : K ⊆ A.arrowDomain a)
    (f : A.Model → ℂ) :
    (∫ y in A.arrow a '' K, f y ∂nativeMetricMeasure A g (A.targetChart a)) =
      ∫ x in K, f (A.arrow a x) ∂nativeMetricMeasure A g (A.sourceChart a) :=
  actualIF02Data.nativeMeasureIntegral M A L g a K hK hKs f

/-- Returned-data evaluation of an ORIGINAL continuous native top form. -/
theorem actualIF02Data_original_top_form_consumer {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (a : A.Arrow) (x : A.Model)
    (form : ContinuousAlternatingMap ℝ A.Model ℂ (Fin A.dimension)) :
    form (fun i => A.derivative a x (nativeBasis A i)) =
      (A.derivative a x).toContinuousLinearMap.det • form (nativeBasis A) :=
  actualIF02Data.originalNativeTopForm M A a x form.toAlternatingMap

#print axioms actualIF02Data_original_top_form_consumer
#print axioms actualIF02Data
#print axioms actualIF02Data_native_consumer
end KnotHolonomy.ContractRevision20261117.SourceForward0306
