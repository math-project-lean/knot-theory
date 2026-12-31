import KnotHolonomy.Dots.Development.SingularAnalysis.SU2PhysicalDomain
import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanMatrixDomain

/-!
# The physical domain maps into the existing actual matrix weak domain

The bridge below uses literal Matrix2 fields with the original Elementwise norm.
It proves their actual distributional derivative equation, then packages them in
the existing EuclideanMatrixDomain.MatrixWeakH1, without a replacement domain.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise SchwartzMap LineDeriv
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient
open SU2HilbertTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Literal coefficient map and actual Bochner test pairing, without a Hilbert matrix norm. -/
theorem matrix_distribution_apply (u : Lp Color 2 (volume : Measure E)) (φ : 𝓢(E, ℂ)) :
    (matrixCLM.compLp u : 𝓢'(E, Matrix2)) φ = matrixCLM ((u : 𝓢'(E, Color)) φ) := by
  have hi : Integrable (fun x : E => φ x • u x) volume :=
    memLp_one_iff_integrable.mp ((φ.memLp 2 volume).smul (Lp.memLp u))
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
    ← matrixCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [matrixCLM.coeFn_compLp u] with x hx
  rw [hx, map_smul]

theorem matrix_weakDerivative (m : E) (u v : Lp Color 2 (volume : Measure E))
    (h : (v : 𝓢'(E, Color)) = ∂_{m} (u : 𝓢'(E, Color))) :
    (matrixCLM.compLp v : 𝓢'(E, Matrix2)) = ∂_{m} (matrixCLM.compLp u : 𝓢'(E, Matrix2)) := by
  ext φ
  rw [matrix_distribution_apply, h, TemperedDistribution.lineDerivOp_apply_apply,
    TemperedDistribution.lineDerivOp_apply_apply, matrix_distribution_apply]

/-- Actual inclusion of the original su(2)-valued L2 value into literal matrix L2. -/
def actualMatrixValue : physicalH1 (E := E) →L[ℝ] Lp Matrix2 2 (volume : Measure E) :=
  (SU2Coordinates.inclusion.compLpL 2 volume).comp actualValue

def actualMatrixDerivative (m : E) : physicalH1 (E := E) →L[ℝ] Lp Matrix2 2 (volume : Measure E) :=
  (SU2Coordinates.inclusion.compLpL 2 volume).comp (actualDerivative m)

theorem matrix_embedL2 (u : Lp HilbertSU2 2 (volume : Measure E)) :
    matrixCLM.compLp (embedL2 volume u) =
      SU2Coordinates.inclusion.compLp (SU2HilbertTrace.toActualL2 volume u) := by
  apply Lp.ext
  filter_upwards [matrixCLM.coeFn_compLp (embedL2 volume u),
    realEmbedding.toContinuousLinearMap.coeFn_compLpL u,
    SU2Coordinates.inclusion.coeFn_compLp (SU2HilbertTrace.toActualL2 volume u),
    SU2HilbertTrace.toActual.toContinuousLinearMap.coeFn_compLpL u] with x hm he hi ha
  change embedL2 volume u x = _ at he
  change SU2HilbertTrace.toActualL2 volume u x = _ at ha
  rw [hm, he, hi, ha]
  exact matrix_realEmbed (u x)

theorem actualMatrixValue_eq (u : physicalH1 (E := E)) :
    actualMatrixValue u = matrixCLM.compLp (EuclideanDerivatives.value u.val) := by
  rw [← embed_physicalValue u, matrix_embedL2]
  rfl

theorem actualMatrixDerivative_eq (m : E) (u : physicalH1 (E := E)) :
    actualMatrixDerivative m u = matrixCLM.compLp (EuclideanDerivatives.derivative m u.val) := by
  rw [← embed_physicalDerivative m u, matrix_embedL2]
  rfl

/-- The recovered real su(2) fields satisfy the literal matrix distribution equation. -/
theorem actualMatrixDerivative_weak (m : E) (u : physicalH1 (E := E)) :
    (actualMatrixDerivative m u : 𝓢'(E, Matrix2)) = ∂_{m} (actualMatrixValue u : 𝓢'(E, Matrix2)) := by
  rw [actualMatrixDerivative_eq, actualMatrixValue_eq]
  exact matrix_weakDerivative m _ _ (EuclideanDerivatives.derivative_is_weakDerivative m u.val)

theorem actualMatrixValue_mem_su2_ae (u : physicalH1 (E := E)) :
    ∀ᵐ x ∂volume, actualMatrixValue u x ∈ su2 := by
  filter_upwards [SU2Coordinates.inclusion.coeFn_compLpL (actualValue u)] with x hx
  change actualMatrixValue u x = _ at hx
  rw [hx]
  exact (actualValue u x).property

theorem actualMatrixDerivative_mem_su2_ae (m : E) (u : physicalH1 (E := E)) :
    ∀ᵐ x ∂volume, actualMatrixDerivative m u x ∈ su2 := by
  filter_upwards [SU2Coordinates.inclusion.coeFn_compLpL (actualDerivative m u)] with x hx
  change actualMatrixDerivative m u x = _ at hx
  rw [hx]
  exact (actualDerivative m u x).property

/-- The actual value/derivative tuple on the existing ambient Euclidean four-space. -/
def ambientMatrixGraph : AmbientPhysicalH1 →L[ℝ]
    (EuclideanMatrixDomain.MatrixL2 × (Fin 4 → EuclideanMatrixDomain.MatrixL2)) :=
  actualMatrixValue.prod (ContinuousLinearMap.pi
    (fun j => actualMatrixDerivative (EuclideanWeakGraph.ambientDirections j)))

/-- Genuine continuous-linear map into the pre-existing actual matrix weak domain. -/
def toMatrixWeakH1 : AmbientPhysicalH1 →L[ℝ] EuclideanMatrixDomain.MatrixWeakH1 :=
  ambientMatrixGraph.codRestrict
    ((EuclideanWeakGraph.weakGraph (F := Matrix2) EuclideanWeakGraph.ambientDirections).toSubmodule.restrictScalars ℝ)
    (fun u => (EuclideanWeakGraph.mem_weakGraph_iff _ _).mpr
      (fun j => actualMatrixDerivative_weak (EuclideanWeakGraph.ambientDirections j) u))

@[simp] theorem matrixWeak_value (u : AmbientPhysicalH1) :
    EuclideanMatrixDomain.value (toMatrixWeakH1 u) = actualMatrixValue u := rfl

@[simp] theorem matrixWeak_derivative (j : Fin 4) (u : AmbientPhysicalH1) :
    EuclideanMatrixDomain.derivative j (toMatrixWeakH1 u) =
      actualMatrixDerivative (EuclideanWeakGraph.ambientDirections j) u := rfl

/-- The sharper physical-real norm constant is retained after L2 realization. -/
theorem norm_matrix_embedL2_le (u : Lp HilbertSU2 2 (volume : Measure E)) :
    ‖matrixCLM.compLp (embedL2 volume u)‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [matrixCLM.coeFn_compLp (embedL2 volume u),
    realEmbedding.toContinuousLinearMap.coeFn_compLpL u] with x hm he
  change embedL2 volume u x = _ at he
  rw [hm, he]
  change ‖matrix (realEmbed (u x))‖ ≤ _
  rw [matrix_realEmbed, norm_toMatrix]
  exact norm_toActual_le (u x)

theorem norm_actualMatrixValue_le (u : physicalH1 (E := E)) : ‖actualMatrixValue u‖ ≤ ‖u‖ := by
  rw [actualMatrixValue_eq, ← embed_physicalValue]
  exact (norm_matrix_embedL2_le (physicalValue u)).trans (norm_physicalValue_le u)

theorem norm_actualMatrixDerivative_le (m : E) (u : physicalH1 (E := E)) :
    ‖actualMatrixDerivative m u‖ ≤ (2 * Real.pi * ‖m‖) * ‖u‖ := by
  rw [actualMatrixDerivative_eq, ← embed_physicalDerivative m]
  exact (norm_matrix_embedL2_le (physicalDerivative m u)).trans (norm_physicalDerivative_le m u)

/-- Explicit comparison to the max graph norm of the pre-existing actual matrix domain. -/
theorem norm_toMatrixWeakH1_le (u : AmbientPhysicalH1) :
    ‖toMatrixWeakH1 u‖ ≤ max 1 (2 * Real.pi) * ‖u‖ := by
  change max ‖actualMatrixValue u‖
    ‖fun j => actualMatrixDerivative (EuclideanWeakGraph.ambientDirections j) u‖ ≤ _
  apply max_le
  · exact (norm_actualMatrixValue_le u).trans
      (by nlinarith [le_max_left (1 : ℝ) (2 * Real.pi), norm_nonneg u])
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    have h := norm_actualMatrixDerivative_le (EuclideanWeakGraph.ambientDirections j) u
    have hn : ‖EuclideanWeakGraph.ambientDirections j‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one j
    rw [hn, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient
