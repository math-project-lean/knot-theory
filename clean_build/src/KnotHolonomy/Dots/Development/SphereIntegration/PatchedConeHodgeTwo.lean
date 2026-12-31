import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCross

/-! Actual native Hodge map from continuous alternating bilinear values to
one-forms, in the proved positive orthonormal cone frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def patchedConeHodgeTwo (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V) :
    TangentSpace (𝓡 3) p →L[ℝ] V :=
  ∑ i : Fin 3, (patchedConeCoframe K nu z₀ p i).smulRight
    (W (patchedConeFrame K nu z₀ p (coneHodgeFirst i)) (patchedConeFrame K nu z₀ p (coneHodgeSecond i)))

theorem patchedConeHodgeTwo_apply (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (u : TangentSpace (𝓡 3) p) :
    patchedConeHodgeTwo K nu z₀ p W u = ∑ i : Fin 3, patchedConeCoframe K nu z₀ p i u •
      W (patchedConeFrame K nu z₀ p (coneHodgeFirst i)) (patchedConeFrame K nu z₀ p (coneHodgeSecond i)) := by
  simp only [patchedConeHodgeTwo, sum_apply, ContinuousLinearMap.smulRight_apply]

theorem patchedConeHodgeTwo_frame (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V) (i : Fin 3) :
    patchedConeHodgeTwo K nu z₀ p W (patchedConeFrame K nu z₀ p i) =
      W (patchedConeFrame K nu z₀ p (coneHodgeFirst i)) (patchedConeFrame K nu z₀ p (coneHodgeSecond i)) := by
  simp [patchedConeHodgeTwo, sum_apply, ContinuousLinearMap.smulRight_apply, patchedConeCoframe_frame K hnu]

theorem nativeOneForm_eq_of_cone_frame (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a b : TangentSpace (𝓡 3) p →L[ℝ] V)
    (h : ∀ i, a (patchedConeFrame K nu z₀ p i) = b (patchedConeFrame K nu z₀ p i)) : a = b := by
  ext u
  obtain ⟨x, rfl⟩ := patchedConeFrameMap_surjective K hnu z₀ p u
  simp only [patchedConeFrameMap_apply, map_sum, map_smul, h]

theorem nativeTwoForm_eq_of_cone_frame (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (A B : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (h : ∀ i j, A (patchedConeFrame K nu z₀ p i) (patchedConeFrame K nu z₀ p j) =
      B (patchedConeFrame K nu z₀ p i) (patchedConeFrame K nu z₀ p j)) : A = B := by
  ext u v
  obtain ⟨x, rfl⟩ := patchedConeFrameMap_surjective K hnu z₀ p u
  obtain ⟨y, rfl⟩ := patchedConeFrameMap_surjective K hnu z₀ p v
  simp only [patchedConeFrameMap_apply, map_sum, map_smul, sum_apply, smul_apply, h]

end KnotHolonomy.Dots.Development.SphereIntegration
