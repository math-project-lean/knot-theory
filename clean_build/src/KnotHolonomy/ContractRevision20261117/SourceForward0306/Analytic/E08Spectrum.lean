import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08ConjugateIntegral
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteFourier
open NativeEuclideanL2

def modelReflection (d : ℕ) : NativeE d ≃ₗᵢ[ℝ] NativeE d :=
  LinearIsometryEquiv.neg ℝ

def reflectionL2 (d r : ℕ) :
    Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) →ₗᵢ[ℝ]
      Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (modelReflection d) (modelReflection d).measurePreserving

def reflectionSchwartz (d r : ℕ) :
    SchwartzMap (NativeE d) (ComplexCoefficient r) →L[ℝ]
      SchwartzMap (NativeE d) (ComplexCoefficient r) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (modelReflection d).toContinuousLinearEquiv

def conjugateSchwartz (d r : ℕ) :
    SchwartzMap (NativeE d) (ComplexCoefficient r) →L[ℝ]
      SchwartzMap (NativeE d) (ComplexCoefficient r) :=
  SchwartzMap.postcompCLM (coefficientConjugate r)

theorem reflectionSchwartz_toLp (d r : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    reflectionL2 d r (f.toLp 2 volume) =
      (reflectionSchwartz d r f).toLp 2 volume := by
  apply Lp.ext
  have hc := (modelReflection d).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (f.coeFn_toLp 2 volume)
  filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp 2 volume)
    (modelReflection d).measurePreserving, hc,
    (reflectionSchwartz d r f).coeFn_toLp 2 volume] with x hx hy hz
  change reflectionL2 d r (f.toLp 2 volume) x = (f.toLp 2 volume) (-x) at hx
  change (f.toLp 2 volume) (-x) = f (-x) at hy
  rw [hx, hy, hz]
  rfl

theorem conjugateSchwartz_toLp (d r : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    coefficientConjugateL2 d r (f.toLp 2 volume) =
      (conjugateSchwartz d r f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [coefficientConjugateL2_ae d r (f.toLp 2 volume),
    f.coeFn_toLp 2 volume, (conjugateSchwartz d r f).coeFn_toLp 2 volume]
    with x hx hy hz
  ext j
  rw [hz]
  change coefficientConjugateL2 d r (f.toLp 2 volume) x j =
    coefficientConjugate r (f x) j
  rw [hx, hy, coefficientConjugate_apply]

theorem schwartz_fourier_conjugate_reflection (d r : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    FourierTransform.fourier (conjugateSchwartz d r f) =
      conjugateSchwartz d r (reflectionSchwartz d r (FourierTransform.fourier f)) := by
  ext x : 1
  change (FourierTransform.fourier (conjugateSchwartz d r f)) x =
    coefficientConjugate r ((FourierTransform.fourier f) (-x))
  rw [congrFun (SchwartzMap.fourier_coe (conjugateSchwartz d r f)) x,
    congrFun (SchwartzMap.fourier_coe f) (-x)]
  exact coefficientConjugate_fourier d r (fun y => f y) x

theorem fourier_conjugate_reflection_onSchwartz (d r : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    finiteComplexFourier d r (coefficientConjugateL2 d r (f.toLp 2 volume)) =
      coefficientConjugateL2 d r
        (reflectionL2 d r (finiteComplexFourier d r (f.toLp 2 volume))) := by
  change FourierTransform.fourier (coefficientConjugateL2 d r (f.toLp 2 volume)) =
    coefficientConjugateL2 d r
      (reflectionL2 d r (FourierTransform.fourier (f.toLp 2 volume)))
  rw [conjugateSchwartz_toLp, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.toLp_fourier_eq, reflectionSchwartz_toLp, conjugateSchwartz_toLp,
    schwartz_fourier_conjugate_reflection]

/-- Extension uses the actual installed dense Schwartz insertion into L2.
No dense-range, spectral symmetry or native H0 presentation is assumed. -/
theorem fourier_conjugate_reflection_L2 (d r : ℕ)
    (z : Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d))) :
    finiteComplexFourier d r (coefficientConjugateL2 d r z) =
      coefficientConjugateL2 d r (reflectionL2 d r (finiteComplexFourier d r z)) := by
  have hd := SchwartzMap.denseRange_toLpCLM
    (E := NativeE d) (F := ComplexCoefficient r) (p := (2 : ENNReal))
    (μ := (volume : Measure (NativeE d))) (by norm_num)
  have he := hd.equalizer
    ((finiteComplexFourier d r).continuous.comp (coefficientConjugateL2 d r).continuous)
    ((coefficientConjugateL2 d r).continuous.comp
      ((reflectionL2 d r).continuous.comp (finiteComplexFourier d r).continuous))
    (by funext f; exact fourier_conjugate_reflection_onSchwartz d r f)
  exact congrFun he z

end NativeFiniteFourier
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.reflectionSchwartz_toLp
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.schwartz_fourier_conjugate_reflection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.fourier_conjugate_reflection_L2
