import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe

/-! Genuine global smoothness of the constructed native orthonormal coframe,
proved through actual coordinate velocities rather than model tangent arrays. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold Bundle
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

def complementRoundVelocity (K : Representative) (z₀ : Circle) (p : Complement K) :
    TangentSpace (𝓡 3) p →L[ℝ] R3 :=
  complementFrameScale K z₀ p • mvfderiv (𝓡 3) (complementCoordinates K z₀) p

theorem complementRoundVelocity_frame (K : Representative) (z₀ : Circle)
    (p : Complement K) (x : R3) :
    complementRoundVelocity K z₀ p (complementRoundFrame K z₀ p x) = x := by
  change complementFrameScale K z₀ p • mvfderiv (𝓡 3) (complementCoordinates K z₀) p
    ((complementFrameScale K z₀ p)⁻¹ • complementCoordinateFrame K z₀ p x) = x
  rw [map_smul, complementCoordinateFrame_velocity, smul_smul,
    mul_inv_cancel₀ (complementFrameScale_pos K z₀ p).ne', one_smul]

theorem complementRoundFrame_velocity_reconstruct (K : Representative) (z₀ : Circle)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    complementRoundFrame K z₀ p (complementRoundVelocity K z₀ p u) = u := by
  obtain ⟨x, rfl⟩ := complementRoundFrame_surjective K z₀ p u
  rw [complementRoundVelocity_frame]

theorem complementFrameScale_contMDiff (K : Representative) (z₀ : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (complementFrameScale K z₀) := by
  have h := (complementFrameScale_inv_contMDiff K z₀).inv₀
    (fun p => inv_ne_zero (complementFrameScale_pos K z₀ p).ne')
  simpa only [inv_inv] using h

/-- Actual coordinate differentiation evaluated on the genuine tangent bundle. -/
theorem complementCoordinateVelocity_contMDiff (K : Representative) (z₀ : Circle) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, R3) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        mvfderiv (𝓡 3) (complementCoordinates K z₀) u.proj u.2) :=
  (contMDiff_snd_tangentBundle_modelSpace R3 𝓘(ℝ, R3) (n := ∞)).comp
    ((complementCoordinates_contMDiff K z₀).contMDiff_tangentMap (by simp))

theorem complementRoundVelocity_contMDiff (K : Representative) (z₀ : Circle) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, R3) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => complementRoundVelocity K z₀ u.proj u.2) := by
  have hb : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => u.proj) := contMDiff_proj _
  exact ((complementFrameScale_contMDiff K z₀).comp hb).smul
    (complementCoordinateVelocity_contMDiff K z₀)

/-- The coframe's coefficients act on actual differentiated round velocities. -/
theorem patchedConeCoframe_apply_coordinates (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (i : Fin 3) (u : TangentSpace (𝓡 3) p) :
    patchedConeCoframe K nu z₀ p i u = patchedConeCoefficientBilin K nu z₀ p
      (gsThreeNormalized (patchedConeCoefficientBilin K nu z₀ p) i)
      (complementRoundVelocity K z₀ p u) := by
  rw [patchedConeCoframe, patchedConeFlat_apply, patchedConeCoefficientBilin_apply,
    complementRoundFrame_velocity_reconstruct]
  rfl

/-- Global native tangent-bundle smoothness of each actual orthonormal covector. -/
theorem patchedConeCoframe_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (i : Fin 3) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => patchedConeCoframe K nu z₀ u.proj i u.2) := by
  have hb : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => u.proj) := contMDiff_proj _
  have hc := (gsThreeNormalized_native_contMDiff K hnu z₀ i).comp hb
  have hv := complementRoundVelocity_contMDiff K z₀
  simp only [patchedConeCoframe_apply_coordinates, patchedConeCoefficientBilin, Matrix.toBilin'_apply]
  apply contMDiff_finsetSum
  intro j _
  apply contMDiff_finsetSum
  intro k _
  exact ((contMDiff_pi_space.mp hc j).mul ((patchedConeGram_entry_contMDiff K nu z₀ j k).comp hb)).mul
    (contMDiff_pi_space.mp hv k)

end KnotHolonomy.Dots.Development.SphereIntegration
