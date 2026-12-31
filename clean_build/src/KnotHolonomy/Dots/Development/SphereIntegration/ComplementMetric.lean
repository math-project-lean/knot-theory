import KnotHolonomy.Dots.Development.SphereIntegration.RoundMetric
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementChart

/-! The actual round pairing restricted to the fixed open complement. Its
ambient tangent derivative is injective, and its global-coordinate Gram law
is derived by the genuine manifold chain rule rather than by identifying
model tangent coordinates with an orthonormal frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

/-- Genuine ambient inclusion of the actual open complement. -/
def complementAmbientMap (K : Representative) (p : Complement K) : E4 := (p : S3)

theorem complementAmbientMap_contMDiff (K : Representative) :
    ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (complementAmbientMap K) :=
  contMDiff_coe_sphere.comp (inclusion K).contMDiff

def complementAmbientTangent (K : Representative) (p : Complement K) :
    TangentSpace (𝓡 3) p →L[ℝ] E4 := mvfderiv (𝓡 3) (complementAmbientMap K) p

theorem complementAmbientTangent_eq (K : Representative) (p : Complement K) :
    complementAmbientTangent K p = (sphereAmbientTangent (p : S3)).comp
      (mfderiv (𝓡 3) (𝓡 3) (inclusion K) p) :=
  mvfderiv_comp p ((contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiable (by simp) (p : S3))
    ((inclusion K).contMDiff.mdifferentiable (by simp) p)

theorem complementAmbientTangent_injective (K : Representative) (p : Complement K) :
    Injective (complementAmbientTangent K p) := by
  rw [complementAmbientTangent_eq]
  exact (sphereAmbientTangent_injective (p : S3)).comp
    ((inclusion K).isImmersion.mfderiv_injective (by simp) p)

def complementRoundInner (K : Representative) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) : ℝ :=
  ⟪complementAmbientTangent K p u, complementAmbientTangent K p v⟫_ℝ

theorem complementRoundInner_self_pos (K : Representative) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) (hu : u ≠ 0) : 0 < complementRoundInner K p u u := by
  apply real_inner_self_pos.mpr
  intro h
  apply hu
  exact (complementAmbientTangent_injective K p)
    (h.trans (map_zero (complementAmbientTangent K p)).symm)

/-- Exact ambient-map factorization through the single actual global chart. -/
theorem complementAmbientMap_eq_rotated (K : Representative) (z₀ : Circle) :
    complementAmbientMap K = rotatedAmbientMap (K z₀) ∘ complementCoordinates K z₀ := by
  funext p
  exact (congrArg (fun q : S3 => (q : E4))
    (rotatedChart_right_inv _ _ (complementPoint_ne_pole K z₀ p))).symm

/-- The actual global coordinate derivative factors the actual ambient tangent
inclusion; both derivatives are explicit and source norm changes are retained. -/
theorem complementAmbientTangent_coordinates (K : Representative) (z₀ : Circle)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    complementAmbientTangent K p u =
      fderiv ℝ (rotatedAmbientMap (K z₀)) (complementCoordinates K z₀ p)
        (mvfderiv (𝓡 3) (complementCoordinates K z₀) p u) := by
  have hc := mvfderiv_comp p
    ((rotatedAmbientMap_contDiff (K z₀)).contMDiff.mdifferentiable (by simp)
      (complementCoordinates K z₀ p))
    ((complementCoordinates_contMDiff K z₀).mdifferentiable (by simp) p)
  rw [← complementAmbientMap_eq_rotated K z₀, mvfderiv_eq_fderiv] at hc
  have h := congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] E4 => L u) hc
  exact h

/-- The round metric written through actual global coordinate velocities. -/
theorem complementRoundInner_coordinates (K : Representative) (z₀ : Circle)
    (p : Complement K) (u v : TangentSpace (𝓡 3) p) :
    complementRoundInner K p u v =
      (4 / (OrientedSphereChart.squaredRadius (complementCoordinates K z₀ p) + 4)) ^ 2 *
        ∑ i : Fin 3, (mvfderiv (𝓡 3) (complementCoordinates K z₀) p u) i *
          (mvfderiv (𝓡 3) (complementCoordinates K z₀) p v) i := by
  simp only [complementRoundInner, complementAmbientTangent_coordinates K z₀]
  exact rotatedChart_derivative_inner (K z₀) _ _ _

end KnotHolonomy.Dots.Development.SphereIntegration
