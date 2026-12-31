import KnotHolonomy.Dots.Development.SingularAnalysis.SU2CoulombPhysical

/-!
# The actual real smooth core and dense value domain

Real Hilbert-su(2) Schwartz one-form fields enter the physical Bessel domain by
the literal coefficient embedding. Their values and real derivatives are proved,
and their actual L2 density establishes dense definition of the real operator.
This file does not assume density in the physical H1 graph norm.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm

/-- The literal real-to-complex embedding on Schwartz one-form fields. -/
def complexSchwartz : 𝓢(Base, RealForm) →L[ℝ] 𝓢(Base, ComplexForm) :=
  SchwartzMap.postcompCLM realEmbedding.toContinuousLinearMap

@[simp] theorem complexSchwartz_apply (a : 𝓢(Base, RealForm)) (x : Base) :
    complexSchwartz a x = realEmbedding (a x) := rfl

theorem complexSchwartz_derivative (m : Base) (a : 𝓢(Base, RealForm)) :
    ∂_{m} (complexSchwartz a) = complexSchwartz (∂_{m} a) := by
  apply SchwartzMap.ext
  intro x
  change fderiv ℝ (fun y => realEmbedding (a y)) x m = realEmbedding (fderiv ℝ a x m)
  exact congrArg (fun L : Base →L[ℝ] ComplexForm => L m)
    ((realEmbedding.toContinuousLinearMap.hasFDerivAt.comp x (a.hasFDerivAt x)).fderiv)

def realCoreLift : 𝓢(Base, RealForm) →L[ℝ] OneFormH1 :=
  (EuclideanSchwartzCore.lift.restrictScalars ℝ).comp complexSchwartz

/-- The lift lands in the physical domain by a proved reality statement. -/
theorem realCoreLift_mem (a : 𝓢(Base, RealForm)) : realCoreLift a ∈ physicalDomain := by
  rw [mem_physicalDomain]
  change conjugateL2 (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (complexSchwartz a))) =
    EuclideanDerivatives.value (EuclideanSchwartzCore.lift (complexSchwartz a))
  rw [EuclideanSchwartzCore.value_lift]
  apply Lp.ext
  filter_upwards [conjugationCLM.coeFn_compLpL ((complexSchwartz a).toLp 2 volume),
    (complexSchwartz a).coeFn_toLp 2 volume] with x hc ha
  change conjugateL2 ((complexSchwartz a).toLp 2 volume) x = _ at hc
  rw [hc, ha]
  exact conjugation_realEmbedding (a x)

/-- Actual real Schwartz one-forms embedded in the complete physical H1 domain. -/
def physicalSchwartz : 𝓢(Base, RealForm) →L[ℝ] PhysicalH1 :=
  realCoreLift.codRestrict physicalDomain.toSubmodule realCoreLift_mem

/-- Actual L2 values of the real core. -/
@[simp] theorem physicalValue_physicalSchwartz (a : 𝓢(Base, RealForm)) :
    physicalValue (physicalSchwartz a) = a.toLp 2 volume := by
  change recoverL2 (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (complexSchwartz a))) = _
  rw [EuclideanSchwartzCore.value_lift]
  apply Lp.ext
  filter_upwards [realRecovery.coeFn_compLpL ((complexSchwartz a).toLp 2 volume),
    (complexSchwartz a).coeFn_toLp 2 volume, a.coeFn_toLp 2 volume] with x hr hc ha
  change recoverL2 ((complexSchwartz a).toLp 2 volume) x = _ at hr
  rw [hr, hc, ha]
  exact realRecovery_realEmbedding (a x)

/-- The real derivative realization is the literal derivative of the smooth one-form field. -/
@[simp] theorem physicalDerivative_physicalSchwartz (m : Base) (a : 𝓢(Base, RealForm)) :
    physicalDerivative m (physicalSchwartz a) = (∂_{m} a).toLp 2 volume := by
  change recoverL2 (EuclideanDerivatives.derivative m (EuclideanSchwartzCore.lift (complexSchwartz a))) = _
  rw [EuclideanSchwartzCore.derivative_lift, complexSchwartz_derivative]
  apply Lp.ext
  filter_upwards [realRecovery.coeFn_compLpL ((complexSchwartz (∂_{m} a)).toLp 2 volume),
    (complexSchwartz (∂_{m} a)).coeFn_toLp 2 volume, (∂_{m} a).coeFn_toLp 2 volume] with x hr hc ha
  change recoverL2 ((complexSchwartz (∂_{m} a)).toLp 2 volume) x = _ at hr
  rw [hr, hc, ha]
  exact realRecovery_realEmbedding ((∂_{m} a) x)

/-- Actual dense definition in Hilbert-su(2)-valued one-form L2. -/
theorem physicalValue_denseRange : DenseRange physicalValue := by
  apply Dense.mono ?_ (SchwartzMap.denseRange_toLpCLM (E := Base) (F := RealForm)
    (μ := (volume : Measure Base)) (p := 2) ENNReal.ofNat_ne_top)
  rintro _ ⟨a, rfl⟩
  exact ⟨physicalSchwartz a, physicalValue_physicalSchwartz a⟩

/-- The actual derivative tensor used by the real normalized block. -/
def realApplyDerivative (L : Base →L[ℝ] RealForm) : RealForm :=
  realRecovery (applyDerivative (realEmbedding.toContinuousLinearMap.comp L))

/-- The real operator agrees a.e. with actual Frechet differentiation on real Schwartz fields. -/
theorem physicalFlatOperator_onSchwartz_ae (a : 𝓢(Base, RealForm)) :
    physicalFlatOperator (physicalSchwartz a) =ᵐ[volume]
      (fun x => realApplyDerivative (fderiv ℝ (fun y => a y) x)) := by
  filter_upwards [realRecovery.coeFn_compLpL
    (flatOperator (EuclideanSchwartzCore.lift (complexSchwartz a))),
    flatOperator_onSchwartz_ae (complexSchwartz a)] with x hr hf
  change physicalFlatOperator (physicalSchwartz a) x = _ at hr
  rw [hr, hf]
  have hd : fderiv ℝ (fun y => complexSchwartz a y) x =
      realEmbedding.toContinuousLinearMap.comp (fderiv ℝ a x) :=
    (realEmbedding.toContinuousLinearMap.hasFDerivAt.comp x (a.hasFDerivAt x)).fderiv
  rw [hd]
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
