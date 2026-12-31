import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity

/-! Exact relative determinant of the actual patched and round metric on
any three genuine native tangent vectors. No basis or determinant certificate
is required of those vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

def nativeVectorCoordinateMatrix (K : Representative) (z₀ : Circle) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => complementRoundVelocity K z₀ p (v j) i

def nativeVectorRoundGram (K : Representative) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => complementRoundInner K p (v i) (v j)

def nativeVectorPatchedGram (K : Representative) (nu : ℝ) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => patchedConeInner K nu p (v i) (v j)

theorem complementRoundInner_eq_velocity_sum (K : Representative) (z₀ : Circle)
    (p : Complement K) (u v : TangentSpace (𝓡 3) p) :
    complementRoundInner K p u v =
      ∑ i : Fin 3, complementRoundVelocity K z₀ p u i * complementRoundVelocity K z₀ p v i := by
  have h := complementRoundFrame_inner K z₀ p
    (complementRoundVelocity K z₀ p u) (complementRoundVelocity K z₀ p v)
  rw [complementRoundFrame_velocity_reconstruct, complementRoundFrame_velocity_reconstruct] at h
  exact h

theorem patchedConeInner_eq_velocity_pairing (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (u v : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p u v = patchedConeCoefficientBilin K nu z₀ p
      (complementRoundVelocity K z₀ p u) (complementRoundVelocity K z₀ p v) := by
  have h := patchedConeCoefficientBilin_apply K nu z₀ p
    (complementRoundVelocity K z₀ p u) (complementRoundVelocity K z₀ p v)
  rw [complementRoundFrame_velocity_reconstruct, complementRoundFrame_velocity_reconstruct] at h
  exact h.symm

theorem nativeVectorRoundGram_eq (K : Representative) (z₀ : Circle) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    nativeVectorRoundGram K p v =
      (nativeVectorCoordinateMatrix K z₀ p v)ᵀ * nativeVectorCoordinateMatrix K z₀ p v := by
  ext i j
  rw [nativeVectorRoundGram, complementRoundInner_eq_velocity_sum K z₀]
  rfl

theorem nativeVectorPatchedGram_eq (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    nativeVectorPatchedGram K nu p v = (nativeVectorCoordinateMatrix K z₀ p v)ᵀ *
      patchedConeGram K nu z₀ p * nativeVectorCoordinateMatrix K z₀ p v := by
  ext i j
  simp only [nativeVectorPatchedGram, patchedConeInner_eq_velocity_pairing K nu z₀,
    patchedConeCoefficientBilin, Matrix.toBilin'_apply, Matrix.mul_apply, Matrix.transpose_apply,
    nativeVectorCoordinateMatrix]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The actual volume ratio multiplies every actual tangent Gram determinant. -/
theorem nativeVectorPatchedGram_det (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    (nativeVectorPatchedGram K nu p v).det =
      (nativeVectorRoundGram K p v).det * (patchedConeGram K nu z₀ p).det := by
  rw [nativeVectorPatchedGram_eq K nu z₀, nativeVectorRoundGram_eq K z₀,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose]
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
