import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeForm
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.AlternatingPairing

/-! The already constructed native cone frame is an actual basis, and its
proved positive volume-one normalization identifies every real three-form
coefficient. No new metric or orientation is chosen here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Module Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

def coneFrameLinearEquiv (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) : R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  LinearEquiv.ofBijective (patchedConeFrameMap K nu z₀ p) ⟨by
    intro x y hxy
    funext i
    have h := congrArg (patchedConeCoframe K nu z₀ p i) hxy
    simpa only [patchedConeCoframe_frameMap K hnu] using h,
    patchedConeFrameMap_surjective K hnu z₀ p⟩

def coneFrameBasis (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p) :=
  (Pi.basisFun ℝ (Fin 3)).map (coneFrameLinearEquiv K hnu z₀ p)

@[simp] theorem coneFrameBasis_apply (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (i : Fin 3) :
    coneFrameBasis K hnu z₀ p i = patchedConeFrame K nu z₀ p i := by
  change patchedConeFrameMap K nu z₀ p ((Pi.basisFun ℝ (Fin 3)) i) = _
  rw [patchedConeFrameMap_apply]
  simp [Pi.basisFun_apply, Pi.single_apply]

/-- Actual positive volume normalization, inherited from the metric owner. -/
theorem coneFrameBasis_volume (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) :
    (patchedConeVolumeForm K nu z₀ p).toAlternatingMap (coneFrameBasis K hnu z₀ p) = 1 := by
  change patchedConeVolumeForm K nu z₀ p (fun i => coneFrameBasis K hnu z₀ p i) = 1
  simp only [coneFrameBasis_apply]
  exact patchedConeVolumeForm_frame K hnu z₀ p

/-- Genuine native tensor coefficient relative to the actual cone volume. -/
theorem nativeThreeForm_eq_cone_coefficient (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (T : TangentSpace (𝓡 3) p [⋀^Fin 3]→ₗ[ℝ] ℝ)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    T v = T (patchedConeFrame K nu z₀ p) * patchedConeVolumeForm K nu z₀ p v := by
  have h := alternating_eq_coefficient_volume (coneFrameBasis K hnu z₀ p) T
    (patchedConeVolumeForm K nu z₀ p).toAlternatingMap (coneFrameBasis_volume K hnu z₀ p) v
  rw [show (coneFrameBasis K hnu z₀ p : Fin 3 → TangentSpace (𝓡 3) p) =
    patchedConeFrame K nu z₀ p from funext (coneFrameBasis_apply K hnu z₀ p)] at h
  convert! h using 1

end KnotHolonomy.Dots.Development.ChernSimonsFunctional
