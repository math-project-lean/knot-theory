import KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexReality
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertBracket
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertBochner

/-!
# Real su(2) fields on the actual Bessel domain

A concrete real projection recovers Hilbert-su(2) fields from the physical subspace
of the complex coefficient L2 space. The H1 domain is the closed subspace already
defined by reality of its value. Its derivatives are real by the distributional
theorem, rather than by adding derivative reality to the domain assumptions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace SchwartzMap
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient
open SU2HilbertTrace

/-- Concrete projection onto physical real coordinates. -/
def realRecover (z : Color) : HilbertSU2 :=
  WithLp.toLp 2 ((z 0).re, ((z 1).re : ℂ) + Complex.I * ((z 2).re : ℂ))

@[simp] theorem realRecover_realEmbed (p : HilbertSU2) : realRecover (realEmbed p) = p := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [realRecover, realEmbed]
  · apply Complex.ext <;> simp [realRecover, realEmbed]

theorem realEmbed_realRecover (z : Color) :
    realEmbed (realRecover z) = (1 / 2 : ℝ) • (z + realConjugate z) := by
  ext j
  fin_cases j <;> apply Complex.ext <;>
    simp [realEmbed, realRecover, realConjugate_apply, Complex.real_smul] <;> ring

theorem realEmbed_realRecover_of_real (z : Color) (hz : realConjugate z = z) :
    realEmbed (realRecover z) = z := by
  rw [realEmbed_realRecover, hz, ← two_smul ℝ z, smul_smul]
  norm_num

theorem norm_realRecover_le (z : Color) : ‖realRecover z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hilbert_norm_sq_coordinates, color_norm_sq]
  simp [realRecover, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (z 0).im, sq_nonneg (z 1).im, sq_nonneg (z 2).im]

def realRecoveryLinear : Color →ₗ[ℝ] HilbertSU2 where
  toFun := realRecover
  map_add' z w := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [realRecover, add_mul] <;> ring
  map_smul' c z := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [realRecover, Complex.real_smul] <;> ring

def realRecovery : Color →L[ℝ] HilbertSU2 :=
  realRecoveryLinear.mkContinuous 1 (fun z => by
    change ‖realRecover z‖ ≤ 1 * ‖z‖
    simpa using norm_realRecover_le z)

@[simp] theorem realRecovery_apply (z : Color) : realRecovery z = realRecover z := rfl

theorem norm_realRecovery_le : ‖realRecovery‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

variable {B : Type*} [MeasurableSpace B] (μ : Measure B)

def embedL2 : Lp HilbertSU2 2 μ →L[ℝ] Lp Color 2 μ :=
  realEmbedding.toContinuousLinearMap.compLpL 2 μ

def recoverL2 : Lp Color 2 μ →L[ℝ] Lp HilbertSU2 2 μ :=
  realRecovery.compLpL 2 μ

theorem norm_embedL2 (u : Lp HilbertSU2 2 μ) : ‖embedL2 μ u‖ = ‖u‖ := by
  have hp : ∀ᵐ x ∂μ, ‖embedL2 μ u x‖ = ‖u x‖ := by
    filter_upwards [realEmbedding.toContinuousLinearMap.coeFn_compLpL u] with x hx
    change embedL2 μ u x = _ at hx
    rw [hx]
    exact realEmbedding.norm_map (u x)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.ge))

@[simp] theorem recoverL2_embedL2 (u : Lp HilbertSU2 2 μ) : recoverL2 μ (embedL2 μ u) = u := by
  apply Lp.ext
  filter_upwards [realRecovery.coeFn_compLpL (embedL2 μ u),
    realEmbedding.toContinuousLinearMap.coeFn_compLpL u] with x hr he
  change recoverL2 μ (embedL2 μ u) x = _ at hr
  change embedL2 μ u x = _ at he
  rw [hr, he]
  exact realRecover_realEmbed (u x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem embedL2_recoverL2_of_real (u : Lp Color 2 (volume : Measure E))
    (hu : conjugateL2 u = u) : embedL2 volume (recoverL2 volume u) = u := by
  apply Lp.ext
  filter_upwards [realEmbedding.toContinuousLinearMap.coeFn_compLpL (recoverL2 volume u),
    realRecovery.coeFn_compLpL u, conjugateL2_ae u] with x he hr hc
  change embedL2 volume (recoverL2 volume u) x = _ at he
  change recoverL2 volume u x = _ at hr
  rw [hu] at hc
  rw [he, hr]
  exact realEmbed_realRecover_of_real (u x) hc.symm

theorem norm_recoverL2_of_real (u : Lp Color 2 (volume : Measure E))
    (hu : conjugateL2 u = u) : ‖recoverL2 volume u‖ = ‖u‖ := by
  rw [← norm_embedL2 volume, embedL2_recoverL2_of_real u hu]

/-- Actual Hilbert-su(2)-valued L2 value of the physical H1 field. -/
def physicalValue : physicalH1 (E := E) →L[ℝ] Lp HilbertSU2 2 (volume : Measure E) :=
  (recoverL2 volume).comp ((EuclideanDerivatives.value.restrictScalars ℝ).comp
    (physicalH1 (E := E)).toSubmodule.subtypeL)

/-- Actual Hilbert-su(2)-valued L2 directional derivative on the same physical domain. -/
def physicalDerivative (m : E) : physicalH1 (E := E) →L[ℝ] Lp HilbertSU2 2 (volume : Measure E) :=
  (recoverL2 volume).comp ((EuclideanDerivatives.derivative m).restrictScalars ℝ |>.comp
    (physicalH1 (E := E)).toSubmodule.subtypeL)

theorem embed_physicalValue (u : physicalH1 (E := E)) :
    embedL2 volume (physicalValue u) = EuclideanDerivatives.value u.val :=
  embedL2_recoverL2_of_real _ ((mem_physicalH1 u.val).mp u.property)

theorem embed_physicalDerivative (m : E) (u : physicalH1 (E := E)) :
    embedL2 volume (physicalDerivative m u) = EuclideanDerivatives.derivative m u.val :=
  embedL2_recoverL2_of_real _ (physicalH1_derivative_real m u)

theorem norm_physicalValue (u : physicalH1 (E := E)) :
    ‖physicalValue u‖ = ‖EuclideanDerivatives.value u.val‖ := by
  rw [← norm_embedL2 volume, embed_physicalValue]

theorem norm_physicalDerivative (m : E) (u : physicalH1 (E := E)) :
    ‖physicalDerivative m u‖ = ‖EuclideanDerivatives.derivative m u.val‖ := by
  rw [← norm_embedL2 volume, embed_physicalDerivative]

/-- The literal actual su(2) subtype is recovered through the already fixed bounded equivalence. -/
def actualValue : physicalH1 (E := E) →L[ℝ] Lp su2 2 (volume : Measure E) :=
  (SU2HilbertTrace.toActualL2 volume).comp physicalValue

def actualDerivative (m : E) : physicalH1 (E := E) →L[ℝ] Lp su2 2 (volume : Measure E) :=
  (SU2HilbertTrace.toActualL2 volume).comp (physicalDerivative m)

theorem norm_physicalValue_le (u : physicalH1 (E := E)) : ‖physicalValue u‖ ≤ ‖u‖ := by
  rw [norm_physicalValue]
  exact EuclideanDerivatives.norm_value_apply_le u.val

theorem norm_physicalDerivative_le (m : E) (u : physicalH1 (E := E)) :
    ‖physicalDerivative m u‖ ≤ (2 * Real.pi * ‖m‖) * ‖u‖ := by
  rw [norm_physicalDerivative]
  exact EuclideanDerivatives.norm_derivative_apply_le m u.val

theorem physicalValue_injective : Function.Injective (physicalValue (E := E)) := by
  intro u v h
  apply Subtype.val_injective
  apply EuclideanDerivatives.value_injective
  simpa only [embed_physicalValue] using congrArg (embedL2 volume) h

/-- Actual ambient model, retaining the Bessel norm and Euclidean volume. -/
abbrev AmbientPhysicalH1 := physicalH1 (E := KnotHolonomy.Dots.SharedGeometry.E4)

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient
