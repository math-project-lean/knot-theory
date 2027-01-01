import KnotHolonomy.P002I02.MetricChristoffelArrow

/-! Canonical tangent coefficient and first-arrow law. The only remaining
primitive equation in this intermediate Native API is the colour equation;
its original-S realization is proved separately on the literal Raw charts. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff
namespace KnotHolonomy.P002I02
open ContractRevision20261117.SourceForward0306
open ContractRevision20261117.SourceForward0306.NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

def metricConnectionCoefficients
    (alpha : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
    (g : NativeMetricData A) : LocalConnectionCoefficients A V where
  coefficient := alpha
  christoffel := metricChristoffel g

theorem metricConnectionCoefficients_tangent_smooth
    (alpha : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
    (g : NativeMetricData A) (i : A.Chart) :
    ContDiffOn ℝ ∞ ((metricConnectionCoefficients alpha g).christoffel i) (A.domain i) :=
  metricChristoffel_smooth g i

theorem metricConnectionCoefficients_primitiveTangent
    (alpha : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
    (g : NativeMetricData A) :
    PrimitiveTangentArrowLaw (metricConnectionCoefficients alpha g) :=
  metricChristoffel_primitiveTangentArrowLaw g _ (fun _ _ _ => rfl)

theorem metricConnectionCoefficients_firstArrow [T2Space M]
    (B : NativeAdjointData A V)
    (alpha : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
    (g : NativeMetricData A)
    (hColour : PrimitiveColourArrowLaw B (metricConnectionCoefficients alpha g)) :
    ActualFirstCovariantArrowLaw B (metricConnectionCoefficients alpha g) :=
  actual_first_covariant_arrow_of_primitive_laws B _ hColour
    (metricConnectionCoefficients_primitiveTangent alpha g)

#print axioms metricConnectionCoefficients_firstArrow
end KnotHolonomy.P002I02
