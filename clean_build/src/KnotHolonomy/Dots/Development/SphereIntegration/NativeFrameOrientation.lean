import KnotHolonomy.Dots.Development.SphereIntegration.CoordinateFrame
import KnotHolonomy.Dots.Development.SphereIntegration.RotatedOrientation

/-! Reconstructed after the 2026-10-06 workspace loss. The determinant is
computed on genuine native tangent vectors through their actual ambient
inclusion derivatives. Its coordinate expression keeps the signed determinant,
not merely its absolute value. This source requires no patched-cone metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Actual outward normal followed by three actual ambient tangent images. -/
def nativeOutwardFirstRows (K : Representative) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) : Matrix (Fin 4) (Fin 4) ℝ :=
  Fin.cons (fun j => complementAmbientMap K p j)
    (fun i j => complementAmbientTangent K p (v i) j)

/-- Row coordinates of genuine tangent vectors under the actual derivative. -/
def nativeFrameCoordinateRows (K : Representative) (z₀ : Circle) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => mvfderiv (𝓡 3) (complementCoordinates K z₀) p (v i) j

/-- Extend a tangent row change by the identity on the outward-normal row. -/
def outwardRowExtension (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (C i))

theorem outwardRowExtension_det (C : Matrix (Fin 3) (Fin 3) ℝ) :
    (outwardRowExtension C).det = C.det := by
  rw [Matrix.det_succ_row_zero]
  simp [outwardRowExtension, Fin.sum_univ_succ, Matrix.submatrix]
  rfl

/-- Coordinate expansion through a continuous linear derivative into E4. -/
theorem coordinateDerivative_expansion (L : R3 →L[ℝ] E4) (u : R3) (j : Fin 4) :
    L u j = ∑ i : Fin 3, u i * L (Pi.single i 1) j := by
  have hu : (∑ i : Fin 3, u i • Pi.single i (1 : ℝ)) = u := by
    ext i
    simp [Pi.single_apply]
  have h := congrArg (PiLp.projₗ (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 4 => ℝ) j)
    (congrArg L hu)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h.symm

/-- Literal row factorization, retaining the genuine ambient coordinate frame. -/
theorem nativeOutwardFirstRows_factor (K : Representative) (z₀ : Circle) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    nativeOutwardFirstRows K p v = outwardRowExtension (nativeFrameCoordinateRows K z₀ p v) *
      rotatedOutwardFirstFrame (K z₀) (complementCoordinates K z₀ p) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [nativeOutwardFirstRows, outwardRowExtension,
      Fin.cons_zero, Fin.cons_succ, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero]
    change complementAmbientMap K p j = rotatedAmbientMap (K z₀) (complementCoordinates K z₀ p) j
    exact congrArg (fun f : Complement K → E4 => f p j) (complementAmbientMap_eq_rotated K z₀)
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [nativeOutwardFirstRows, outwardRowExtension,
      Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    rw [complementAmbientTangent_coordinates K z₀]
    rw [coordinateDerivative_expansion]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    fin_cases k <;> rfl

/-- Exact signed determinant in any actual complement coordinate chart. -/
theorem nativeOutwardFirstRows_det (K : Representative) (z₀ : Circle) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    (nativeOutwardFirstRows K p v).det =
      (nativeFrameCoordinateRows K z₀ p v).det * chartDensity (complementCoordinates K z₀ p) := by
  rw [nativeOutwardFirstRows_factor K z₀, Matrix.det_mul, outwardRowExtension_det,
    rotatedOutwardFirstFrame_det]

/-- The actual coordinate frame has positive ambient outward-first orientation. -/
theorem nativeCoordinateFrame_outward_det (K : Representative) (z₀ : Circle)
    (p : Complement K) :
    (nativeOutwardFirstRows K p (fun i => complementCoordinateFrame K z₀ p (Pi.single i 1))).det =
      chartDensity (complementCoordinates K z₀ p) := by
  rw [nativeOutwardFirstRows_det K z₀]
  have h : nativeFrameCoordinateRows K z₀ p
      (fun i => complementCoordinateFrame K z₀ p (Pi.single i 1)) = 1 := by
    ext i j
    simp [nativeFrameCoordinateRows, complementCoordinateFrame_velocity, Matrix.one_apply,
      Pi.single_apply, eq_comm]
  rw [h, Matrix.det_one, one_mul]

end KnotHolonomy.Dots.Development.SphereIntegration
