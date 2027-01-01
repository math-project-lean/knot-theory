import ActualJacobian
import FixedColour
import DeckTensor036

noncomputable section

open scoped Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem coordinate_trace (b : Module.Basis (Fin 3) ℝ E)
    (P : E ≃ₗ[ℝ] (Fin 3 → ℝ)) (A : E →ₗ[ℝ] E) :
    Matrix.trace (LinearMap.toMatrix b b A) = Matrix.trace (LinearMap.toMatrix' (P.conj A)) := by
  calc
    _ = LinearMap.trace ℝ E A := (LinearMap.trace_eq_matrix_trace ℝ b A).symm
    _ = LinearMap.trace ℝ (Fin 3 → ℝ) (P.conj A) := (LinearMap.trace_conj' A P).symm
    _ = _ := by
      simpa only [LinearMap.toMatrix_eq_toMatrix'] using
        LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3)) (P.conj A)

private theorem colour_pull_entries (T : E ≃ₗᵢ[ℝ] RGB)
    (P : E ≃ₗ[ℝ] (Fin 3 → ℝ)) (L : E ≃L[ℝ] E) :
    colourMatrix (colourPull T L) =
      LinearMap.toMatrix (colourBasis T) (colourBasis T) L.symm.toLinearEquiv.toLinearMap := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_injective P.toLinearMap P.injective
  change colourMatrix (recolour T L.symm.toContinuousLinearMap) = _
  exact colourMatrix_recolour T L.symm.toContinuousLinearMap

theorem hue_trace (T : E ≃ₗᵢ[ℝ] RGB) (P : E ≃ₗ[ℝ] (Fin 3 → ℝ)) (L : E ≃L[ℝ] E) :
    (colourMatrix (colourPull T L)).trace =
      Matrix.trace (LinearMap.toMatrix' (P.conj L.symm.toLinearEquiv.toLinearMap)) := by
  rw [colour_pull_entries T P L]
  exact coordinate_trace (colourBasis T) P L.symm.toLinearEquiv.toLinearMap

theorem hue_curvature_trace (T : E ≃ₗᵢ[ℝ] RGB) (P : E ≃ₗ[ℝ] (Fin 3 → ℝ))
    (L : E ≃L[ℝ] E) (B : E →L[ℝ] E) :
    Matrix.trace (colourMatrix (colourPull T L) * colourMatrix (recolour T B)) =
      Matrix.trace (LinearMap.toMatrix' (P.conj L.symm.toLinearEquiv.toLinearMap) *
        LinearMap.toMatrix' (P.conj B.toLinearMap)) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_injective P.toLinearMap P.injective
  let A : E →ₗ[ℝ] E := L.symm.toLinearEquiv.toLinearMap
  change Matrix.trace (colourMatrix (colourPull T L) * colourMatrix (recolour T B)) =
    Matrix.trace (LinearMap.toMatrix' (P.conj A) * LinearMap.toMatrix' (P.conj B.toLinearMap))
  have hConj : P.conj (A * B.toLinearMap) = (P.conj A) * (P.conj B.toLinearMap) :=
    LinearEquiv.conj_comp P B.toLinearMap A
  calc
    _ = Matrix.trace (LinearMap.toMatrix (colourBasis T) (colourBasis T) (A * B.toLinearMap)) := by
      rw [colour_pull_entries T P L, colourMatrix_recolour, LinearMap.toMatrix_mul]
    _ = Matrix.trace (LinearMap.toMatrix' (P.conj (A * B.toLinearMap))) :=
      coordinate_trace (colourBasis T) P (A * B.toLinearMap)
    _ = _ := by rw [hConj, LinearMap.toMatrix'_mul]

#print axioms hue_trace
#print axioms hue_curvature_trace

end Knot036.Chart

end

