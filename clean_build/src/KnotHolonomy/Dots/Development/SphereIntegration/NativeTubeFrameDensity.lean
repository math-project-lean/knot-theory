import KnotHolonomy.Dots.Development.SphereIntegration.ConeFrameDuality
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall

/-! Actual moving tube basis and coordinate density identities on the genuine inner cone region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- The literal native fields have unit positive volume throughout the actual inner tube. -/
theorem nativeTubeConeVectorField_volume (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) :
    patchedConeVolumeForm K nu z₀ p (fun i => nativeTubeConeVectorField K nu i p) = 1 := by
  let x := nativeTubeSourceOfPoint K p hp
  have hx : ‖x.1.2‖ ≤ innerRadius K := hr
  have h : patchedConeVolumeForm K nu z₀ (nativeTubeParam K x)
      (fun i => nativeTubeConeVectorField K nu i (nativeTubeParam K x)) = 1 := by
    have he : (fun i => nativeTubeConeVectorField K nu i (nativeTubeParam K x)) =
        nativeTubeConeFrame K nu x := funext (nativeTubeConeVectorField_param K nu x)
    rw [he]
    exact patchedConeVolumeForm_tubeFrame K hnu z₀ x hx
  have hxp : nativeTubeParam K x = p := nativeTubeParam_sourceOfPoint K p hp
  rw [hxp] at h
  exact h

/-- Actual cone orthonormality on that same intrinsic inner region. -/
theorem nativeTubeConeVectorField_orthonormal (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) (i j : Fin 3) :
    patchedConeInner K nu p (nativeTubeConeVectorField K nu i p) (nativeTubeConeVectorField K nu j p) =
      if i = j then 1 else 0 := by
  let x := nativeTubeSourceOfPoint K p hp
  have h : patchedConeInner K nu (nativeTubeParam K x)
      (nativeTubeConeVectorField K nu i (nativeTubeParam K x))
      (nativeTubeConeVectorField K nu j (nativeTubeParam K x)) = if i = j then 1 else 0 := by
    rw [nativeTubeConeVectorField_param, nativeTubeConeVectorField_param]
    exact nativeTubeConeFrame_orthonormal K hnu x hr i j
  have hxp : nativeTubeParam K x = p := nativeTubeParam_sourceOfPoint K p hp
  rw [hxp] at h
  exact h

/-- Genuine moving-frame expansion of the exact raised coordinate covectors. -/
theorem nativeConeRaisedCoordinate_tubeFrame (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) (i : Fin 3) :
    nativeConeRaisedCoordinate K nu z₀ p i =
      ∑ j : Fin 3, nativeTubeFrameCoordinates K nu z₀ p j i • nativeTubeConeVectorField K nu j p := by
  let e := nativePositiveFrameBasis K nu z₀ p (fun j => nativeTubeConeVectorField K nu j p)
    (nativeTubeConeVectorField_volume K hnu z₀ hp hr)
  have he (j : Fin 3) : e j = nativeTubeConeVectorField K nu j p := nativePositiveFrameBasis_apply _ _ _ _ _ _ j
  have ho (j k : Fin 3) : patchedConeInner K nu p (e j) (e k) = if j = k then 1 else 0 := by
    rw [he, he]
    exact nativeTubeConeVectorField_orthonormal K hnu.ne' hp hr j k
  change patchedConeSharp K nu z₀ p (nativeCoordinateCovector K z₀ p i) =
    ∑ j : Fin 3, nativeCoordinateCovector K z₀ p i (nativeTubeConeVectorField K nu j p) • nativeTubeConeVectorField K nu j p
  simpa only [he] using patchedConeSharp_basis K hnu.ne' z₀ p e ho (nativeCoordinateCovector K z₀ p i)

/-- The actual coordinate density and moving-frame determinant multiply to one. -/
theorem nativeTubeFrameCoordinates_density_det (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) :
    nativeConeCoordinateDensity K nu z₀ p * Matrix.det (nativeTubeFrameCoordinates K nu z₀ p) = 1 := by
  have h := nativeTubeConeVectorField_volume K hnu z₀ hp hr
  change nativeConeCoordinateDensity K nu z₀ p *
    nativeCoordinateVolumeForm K z₀ p (fun i => nativeTubeConeVectorField K nu i p) = 1 at h
  rw [nativeCoordinateVolumeForm_apply] at h
  change nativeConeCoordinateDensity K nu z₀ p * Matrix.det (nativeTubeFrameCoordinates K nu z₀ p) = 1 at h
  exact h

end KnotHolonomy.Dots.Development.SphereIntegration
