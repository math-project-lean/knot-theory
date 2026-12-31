import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeRegularity
import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity

/-! Actual coordinate volume density and genuinely smooth raised coordinate
covectors for the ordinary cone-volume divergence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold Bundle
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry

def nativeConeCoordinateDensity (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) : ℝ :=
  chartDensity (complementCoordinates K z₀ p) * patchedConeVolumeRatio K nu z₀ p

theorem nativeConeCoordinateDensity_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) : 0 < nativeConeCoordinateDensity K nu z₀ p :=
  mul_pos (chartDensity_pos _) (patchedConeVolumeRatio_pos K hnu z₀ p)

theorem nativeConeCoordinateDensity_eq_sqrt_det (K : Representative) (nu : ℝ)
    (z₀ : Circle) (p : Complement K) :
    nativeConeCoordinateDensity K nu z₀ p = Real.sqrt (patchedConeCoordinateGram K nu z₀ p).det :=
  (patchedConeCoordinateGram_sqrt_det K nu z₀ p).symm

theorem nativeConeCoordinateDensity_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (nativeConeCoordinateDensity K nu z₀) := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (complementFrameScale K z₀) := by
    simpa only [inv_inv] using (complementFrameScale_inv_contMDiff K z₀).inv₀
      (fun p => inv_ne_zero (complementFrameScale_pos K z₀ p).ne')
  exact (hs.pow 3).mul (patchedConeVolumeRatio_contMDiff K hnu z₀)

theorem nativeConeCoordinateDensity_inv_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => (nativeConeCoordinateDensity K nu z₀ p)⁻¹) :=
  (nativeConeCoordinateDensity_contMDiff K hnu z₀).inv₀
    (fun p => (nativeConeCoordinateDensity_pos K hnu z₀ p).ne')

def nativeCoordinateCovector (K : Representative) (z₀ : Circle) (p : Complement K)
    (i : Fin 3) : TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (mvfderiv (𝓡 3) (complementCoordinates K z₀) p)

theorem nativeCoordinateCovector_contMDiff (K : Representative) (z₀ : Circle) (i : Fin 3) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => nativeCoordinateCovector K z₀ u.proj i u.2) :=
  (ContinuousLinearMap.proj i : R3 →L[ℝ] ℝ).contDiff.comp_contMDiff
    (mvfderiv_evaluation_contMDiff (𝓡 3) (complementCoordinates K z₀)
      (complementCoordinates_contMDiff K z₀))

def nativeConeRaisedCoordinate (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (i : Fin 3) : TangentSpace (𝓡 3) p :=
  patchedConeSharp K nu z₀ p (nativeCoordinateCovector K z₀ p i)

theorem patchedConeCoframe_sharp (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (i : Fin 3) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeCoframe K nu z₀ p i (patchedConeSharp K nu z₀ p a) =
      a (patchedConeFrame K nu z₀ p i) := by
  rw [patchedConeCoframe, patchedConeFlat_apply, patchedConeInner_symmetric,
    patchedConeInner_sharp K hnu]

theorem nativeConeRaisedCoordinate_eq_frameSum (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (i : Fin 3) :
    nativeConeRaisedCoordinate K nu z₀ p i =
      ∑ j : Fin 3, nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p j) •
        patchedConeFrame K nu z₀ p j := by
  have h := patchedConeFrame_expansion K hnu z₀ p (nativeConeRaisedCoordinate K nu z₀ p i)
  simp only [nativeConeRaisedCoordinate, patchedConeCoframe_sharp K hnu] at h
  exact h.symm

theorem nativeCoordinateCovector_frame (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (i j : Fin 3) :
    nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p j) =
      (complementFrameScale K z₀ p)⁻¹ * gsThreeNormalized (patchedConeCoefficientBilin K nu z₀ p) j i := by
  change (mvfderiv (𝓡 3) (complementCoordinates K z₀) p
    (complementRoundFrame K z₀ p (gsThreeNormalized (patchedConeCoefficientBilin K nu z₀ p) j))) i = _
  rw [complementRoundFrame, smul_apply, map_smul, complementCoordinateFrame_velocity]
  rfl

theorem nativeConeRaisedCoordinateCoefficient_contMDiff (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (i j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p j)) := by
  have h := (complementFrameScale_inv_contMDiff K z₀).mul
    (contMDiff_pi_space.mp (gsThreeNormalized_native_contMDiff K hnu z₀ j) i)
  convert h using 1
  funext p
  exact nativeCoordinateCovector_frame K nu z₀ p i j

/-- Spatial smoothness is proved on the actual native tangent bundle. -/
theorem nativeConeRaisedCoordinate_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (i : Fin 3) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Complement K => (⟨p, nativeConeRaisedCoordinate K nu z₀ p i⟩ :
        TangentBundle (𝓡 3) (Complement K))) := by
  have hc (j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p j)) :=
    nativeConeRaisedCoordinateCoefficient_contMDiff K hnu z₀ i j
  have hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Complement K => (⟨p, ∑ j : Fin 3,
        nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p j) •
          patchedConeFrame K nu z₀ p j⟩ : TangentBundle (𝓡 3) (Complement K))) :=
    ContMDiff.sum_section (fun j _ => (hc j).smul_section (patchedConeFrame_contMDiff K hnu z₀ j))
  convert hs using 1
  funext p
  exact congrArg (fun v : TangentSpace (𝓡 3) p =>
    (⟨p, v⟩ : TangentBundle (𝓡 3) (Complement K)))
      (nativeConeRaisedCoordinate_eq_frameSum K hnu z₀ p i)

end KnotHolonomy.Dots.Development.SphereIntegration
