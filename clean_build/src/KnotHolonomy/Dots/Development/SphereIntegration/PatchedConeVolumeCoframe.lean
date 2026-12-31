import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeForm

/-! Exact coframe determinant formula for the genuine positive native volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

theorem patchedConeFrameMap_single (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (i : Fin 3) :
    patchedConeFrameMap K nu z₀ p (Pi.single i 1) = patchedConeFrame K nu z₀ p i := by
  rw [patchedConeFrameMap_apply]
  simp [Pi.single_apply]

theorem patchedConeVolumeForm_frameMap (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (v : Fin 3 → R3) :
    patchedConeVolumeForm K nu z₀ p (fun i => patchedConeFrameMap K nu z₀ p (v i)) =
      (Matrix.of v).det := by
  let f := (patchedConeVolumeForm K nu z₀ p).toAlternatingMap.compLinearMap (patchedConeFrameMap K nu z₀ p)
  have hb : f (Pi.basisFun ℝ (Fin 3)) = 1 := by
    change patchedConeVolumeForm K nu z₀ p (fun i => patchedConeFrameMap K nu z₀ p ((Pi.basisFun ℝ (Fin 3)) i)) = 1
    simpa only [Pi.basisFun_apply, patchedConeFrameMap_single] using patchedConeVolumeForm_frame K hnu z₀ p
  have he := f.eq_smul_basis_det (Pi.basisFun ℝ (Fin 3))
  rw [hb, one_smul] at he
  have hv := congrArg (fun g : R3 [⋀^Fin 3]→ₗ[ℝ] ℝ => g v) he
  change patchedConeVolumeForm K nu z₀ p (fun i => patchedConeFrameMap K nu z₀ p (v i)) =
    (Pi.basisFun ℝ (Fin 3)).det v at hv
  exact hv.trans (Pi.basisFun_det_apply v)

/-- Rows are the coframe coordinates of the three genuine input tangents. -/
theorem patchedConeVolumeForm_coframe (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (v : Fin 3 → TangentSpace (𝓡 3) p) :
    patchedConeVolumeForm K nu z₀ p v =
      (Matrix.of (fun i j => patchedConeCoframe K nu z₀ p j (v i))).det := by
  have h := patchedConeVolumeForm_frameMap K hnu z₀ p
    (fun i j => patchedConeCoframe K nu z₀ p j (v i))
  simpa only [patchedConeFrame_reconstruct K hnu] using h

end KnotHolonomy.Dots.Development.SphereIntegration
