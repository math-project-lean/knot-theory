import KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexNorms
import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanDerivatives
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Physical reality of actual distributional derivatives

Conjugation of complex Fourier coefficients is not pointwise reality of a field.
Here physical reality means fixed by coordinate conjugation in physical space.
The derivative result is proved by conjugating Schwartz tests, using actual Bochner
integrals, and the injectivity of the L2-to-distribution map.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient

/-- The actual real-linear coefficient conjugation map. -/
def conjugationCLM : Color →L[ℝ] Color := conjugation.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem conjugationCLM_apply (z : Color) : conjugationCLM z = realConjugate z := rfl

theorem conjugation_complex_smul (c : ℂ) (z : Color) :
    conjugationCLM (c • z) = star c • conjugationCLM z := by
  ext j
  simp [conjugationCLM_apply, realConjugate_apply]

/-- The physical coefficient space is a genuine closed real subspace. -/
def physical : ClosedSubmodule ℝ Color :=
  (⊥ : ClosedSubmodule ℝ Color).comap (conjugationCLM - ContinuousLinearMap.id ℝ Color)

@[simp] theorem mem_physical (z : Color) : z ∈ physical ↔ realConjugate z = z := by
  simp [physical, sub_eq_zero]

theorem physical_isClosed : IsClosed (physical : Set Color) := physical.isClosed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise conjugation of a complex Schwartz test, as a real-linear operation. -/
def conjugateTest (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  φ.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp] theorem conjugateTest_apply (φ : 𝓢(E, ℂ)) (x : E) :
    conjugateTest φ x = star (φ x) := rfl

@[simp] theorem conjugateTest_neg (φ : 𝓢(E, ℂ)) : conjugateTest (-φ) = -conjugateTest φ := by
  ext x
  simp

/-- Conjugating the test commutes with the actual real directional derivative. -/
theorem conjugateTest_derivative (m : E) (φ : 𝓢(E, ℂ)) :
    conjugateTest (∂_{m} φ) = ∂_{m} (conjugateTest φ) := by
  ext x
  change Complex.conjCLE (fderiv ℝ φ x m) = fderiv ℝ (fun y => Complex.conjCLE (φ y)) x m
  symm
  exact congrArg (fun L : E →L[ℝ] ℂ => L m)
    ((Complex.conjCLE.hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Real-linear conjugation on actual physical-space L2 fields. -/
def conjugateL2 : Lp Color 2 (volume : Measure E) →L[ℝ] Lp Color 2 (volume : Measure E) :=
  conjugationCLM.compLpL 2 volume

theorem conjugateL2_ae (u : Lp Color 2 (volume : Measure E)) :
    ∀ᵐ x ∂volume, conjugateL2 u x = realConjugate (u x) :=
  conjugationCLM.coeFn_compLpL u

/-- Actual test-pairing identity; all Bochner integrability hypotheses are discharged. -/
theorem conjugate_distribution_apply (u : Lp Color 2 (volume : Measure E)) (φ : 𝓢(E, ℂ)) :
    (conjugateL2 u : 𝓢'(E, Color)) φ =
      conjugationCLM ((u : 𝓢'(E, Color)) (conjugateTest φ)) := by
  have hi : Integrable (fun x : E => conjugateTest φ x • u x) volume :=
    memLp_one_iff_integrable.mp (((conjugateTest φ).memLp 2 volume).smul (Lp.memLp u))
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
    ← conjugationCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [conjugateL2_ae u] with x hx
  rw [hx, conjugateTest_apply, conjugation_complex_smul, star_star]
  rfl

/-- Weak derivatives commute with physical-space conjugation, proved distributionally. -/
theorem conjugate_weakDerivative (m : E) (u v : Lp Color 2 (volume : Measure E))
    (h : (v : 𝓢'(E, Color)) = ∂_{m} (u : 𝓢'(E, Color))) :
    (conjugateL2 v : 𝓢'(E, Color)) = ∂_{m} (conjugateL2 u : 𝓢'(E, Color)) := by
  ext φ
  rw [conjugate_distribution_apply, h, TemperedDistribution.lineDerivOp_apply_apply,
    TemperedDistribution.lineDerivOp_apply_apply, conjugate_distribution_apply,
    conjugateTest_neg, conjugateTest_derivative]

/-- Physical reality of the value forces physical reality of each actual weak derivative. -/
theorem weakDerivative_real (m : E) (u v : Lp Color 2 (volume : Measure E))
    (h : (v : 𝓢'(E, Color)) = ∂_{m} (u : 𝓢'(E, Color)))
    (hu : conjugateL2 u = u) : conjugateL2 v = v := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := Color) (μ := (volume : Measure E)) (p := 2))
  change (conjugateL2 v : 𝓢'(E, Color)) = (v : 𝓢'(E, Color))
  rw [conjugate_weakDerivative m u v h, hu, ← h]

/-- The result specializes to the already constructed Bessel H1 derivative blocks. -/
theorem h1_derivative_real (m : E) (u : EuclideanDerivatives.H1 E Color)
    (hu : conjugateL2 (EuclideanDerivatives.value u) = EuclideanDerivatives.value u) :
    conjugateL2 (EuclideanDerivatives.derivative m u) = EuclideanDerivatives.derivative m u :=
  weakDerivative_real m _ _ (EuclideanDerivatives.derivative_is_weakDerivative m u) hu

/-- The physical H1 domain imposes reality only on the actual value, not as an extra derivative assumption. -/
def physicalH1 : ClosedSubmodule ℝ (EuclideanDerivatives.H1 E Color) :=
  (⊥ : ClosedSubmodule ℝ (Lp Color 2 (volume : Measure E))).comap
    ((conjugateL2 - ContinuousLinearMap.id ℝ _).comp
      (EuclideanDerivatives.value.restrictScalars ℝ))

@[simp] theorem mem_physicalH1 (u : EuclideanDerivatives.H1 E Color) :
    u ∈ physicalH1 ↔ conjugateL2 (EuclideanDerivatives.value u) = EuclideanDerivatives.value u := by
  simp [physicalH1, sub_eq_zero]

theorem physicalH1_complete : CompleteSpace (physicalH1 (E := E)) := inferInstance

theorem physicalH1_derivative_real (m : E) (u : physicalH1 (E := E)) :
    conjugateL2 (EuclideanDerivatives.derivative m u.val) = EuclideanDerivatives.derivative m u.val :=
  h1_derivative_real m u.val ((mem_physicalH1 u.val).mp u.property)

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient
