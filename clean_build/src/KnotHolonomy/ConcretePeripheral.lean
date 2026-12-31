import KnotHolonomy.ConcreteRepresentation
import KnotHolonomy.MatrixLongitude

/-! The actual inverse-longitude word has the constructed phase on the meridian eigenline. -/
namespace KnotHolonomy
noncomputable section

/-- This uses the actual matrix word, rather than defining its value to be the
printed scalar ratio. The lower-left entry vanishes, so the first coordinate
line is its eigenline with eigenvalue exp(i*beta). -/
theorem concretePeripheral_eigenvalue (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    let M := diagonalMeridian t
    let y : ℝ := 2 * Real.cos ((concretePhaseModel m hm).u t / (m : ℝ))
    (rileyMatrixLongitude m M M⁻¹ (y : ℂ)) 0 0 =
      Complex.exp ((((concretePhaseModel m hm).beta t : ℝ) : ℂ) * Complex.I) ∧
    (rileyMatrixLongitude m M M⁻¹ (y : ℂ)) 1 0 = 0 := by
  let M := diagonalMeridian t
  let u := (concretePhaseModel m hm).u t
  let y : ℝ := 2 * Real.cos (u / (m : ℝ))
  have hrel : rileyMatrixA M M⁻¹ * (rileyMatrixWord m M M⁻¹ (y : ℂ)) ^ m =
      (rileyMatrixWord m M M⁻¹ (y : ℂ)) ^ m * rileyMatrixB M M⁻¹ (y : ℂ) :=
    concreteRiley_matrix_relation m hm t ht
  obtain ⟨_, hentry, hzero⟩ := riley_matrix_longitude_formula m hm M M⁻¹ (y : ℂ)
    (mul_inv_cancel₀ (diagonalMeridian_ne_zero t)) hrel
  have ha : rileyLongitudeA (m : ℤ) (y : ℂ) = (diagonalA m u : ℂ) := by
    simpa only [rileyLongitudeA, matrixChebS_complex_ofReal, diagonalA, Complex.ofReal_sub, y]
  have hb : rileyLongitudeB (m : ℤ) (y : ℂ) = (diagonalB m u : ℂ) := by
    simpa only [rileyLongitudeB, matrixChebS_complex_ofReal, diagonalB, Complex.ofReal_sub, y]
  rw [ha, hb] at hentry
  refine ⟨?_, hzero⟩
  calc
    (rileyMatrixLongitude m M M⁻¹ (y : ℂ)) 0 0 =
        -(M⁻¹ * (diagonalA m u : ℂ) - M * (diagonalB m u : ℂ)) /
          (M * (diagonalA m u : ℂ) - M⁻¹ * (diagonalB m u : ℂ)) := hentry
    _ = diagonalLongitudeRatio m u t := by
      unfold diagonalLongitudeRatio
      dsimp [M]
      congr 1 <;> ring
    _ = Complex.exp ((((concretePhaseModel m hm).beta t : ℝ) : ℂ) * Complex.I) :=
      concreteLongitude_eq_exp_phase m hm t ht

end
end KnotHolonomy