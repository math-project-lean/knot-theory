import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorCoordinateCutoff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Genuine compact smooth globalization of actual native coefficients in
the one complement chart. The cutoff is constructed from the compact exterior;
the resulting Schwartz coefficient agrees with the original coefficient in a
neighborhood of every point where the exterior input can be nonzero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection
open KnotHolonomy.Dots.Development.EuclideanDirac

/-- The literal change from Euclidean Spatial to the existing Pi coordinates.
It preserves Lebesgue measure despite using different equivalent norms. -/
def nativeSpatialToCoordinate : Spatial ≃L[ℝ] R3 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

theorem nativeSpatialToCoordinate_measurePreserving :
    MeasurePreserving nativeSpatialToCoordinate := PiLp.volume_preserving_ofLp (Fin 3)

theorem nativeCoordinateToSpatial_measurePreserving :
    MeasurePreserving nativeSpatialToCoordinate.symm := PiLp.volume_preserving_toLp (Fin 3)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Cut off an actual native coefficient before its genuine coordinate zero extension. -/
def nativeExteriorCoordinateCoefficient (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V) : R3 → V :=
  complementCoordinateExtension K z₀ (fun p => nativeExteriorPlateau K z₀ hR hRt p • F p)

theorem nativeExteriorCoordinateCoefficient_hasCompactSupport (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V) :
    HasCompactSupport (nativeExteriorCoordinateCoefficient K z₀ hR hRt F) :=
  complementCoordinateExtension_hasCompactSupport K z₀
    (nativeExteriorPlateau_hasCompactSupport K z₀ hR hRt).smul_right

theorem nativeExteriorCoordinateCoefficient_contDiff (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ F) :
    ContDiff ℝ ∞ (nativeExteriorCoordinateCoefficient K z₀ hR hRt F) :=
  complementCoordinateExtension_contDiff K z₀
    (nativeExteriorPlateau_hasCompactSupport K z₀ hR hRt).smul_right
    ((nativeExteriorPlateau_contMDiff K z₀ hR hRt).smul hF)

theorem nativeExteriorCoordinateCoefficient_apply (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V) (p : Complement K) :
    nativeExteriorCoordinateCoefficient K z₀ hR hRt F (complementCoordinates K z₀ p) =
      nativeExteriorPlateau K z₀ hR hRt p • F p :=
  complementCoordinateExtension_apply K z₀ _ p

/-- The genuine zero extension commutes with this actual coordinate cutoff. -/
theorem nativeExteriorCoordinateCoefficient_scalar (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V) (x : R3) :
    nativeExteriorCoordinateCoefficient K z₀ hR hRt F x =
      nativeExteriorCoordinateCutoff K z₀ hR hRt x • complementCoordinateExtension K z₀ F x := by
  by_cases hx : x ∈ complementCoordinateOpen K z₀
  · have he := complementCoordinates_parametrization K z₀ ⟨x,hx⟩
    change complementCoordinates K z₀ ((complementCoordinateDiffeomorph K z₀).symm ⟨x,hx⟩) = x at he
    rw [← he,nativeExteriorCoordinateCoefficient_apply,complementCoordinateExtension_apply]
    rfl
  · rw [nativeExteriorCoordinateCoefficient,complementCoordinateExtension_zero K z₀ _ hx,
      complementCoordinateExtension_zero K z₀ _ hx,smul_zero]

theorem nativeExteriorCoordinateCoefficient_tsupport (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V) :
    tsupport (nativeExteriorCoordinateCoefficient K z₀ hR hRt F) ⊆
      tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt) := by
  apply closure_mono
  intro x hx
  by_contra hn
  apply hx
  rw [nativeExteriorCoordinateCoefficient_scalar,notMem_support.mp hn,zero_smul]

/-- Coefficients and all their local derivatives agree near the full actual
coordinate support of the exterior input. -/
theorem nativeExteriorCoordinateCoefficient_germ (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V) (x : R3)
    (hx : x ∈ nativeExteriorCoordinateSet K z₀ R) :
    nativeExteriorCoordinateCoefficient K z₀ hR hRt F =ᶠ[𝓝 x] complementCoordinateExtension K z₀ F := by
  filter_upwards [nativeExteriorCoordinateCutoff_one_germ K z₀ hR hRt x hx] with y hy
  rw [nativeExteriorCoordinateCoefficient_scalar,hy,one_smul]

def nativeExteriorCoordinateSchwartz (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ F) : 𝓢(R3,V) :=
  (nativeExteriorCoordinateCoefficient_hasCompactSupport K z₀ hR hRt F).toSchwartzMap
    (nativeExteriorCoordinateCoefficient_contDiff K z₀ hR hRt F hF)

/-- The actual compact coefficient in the Euclidean operator's Spatial carrier. -/
def nativeExteriorSpatialCoefficient (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ F) : 𝓢(Spatial,V) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ nativeSpatialToCoordinate
    (nativeExteriorCoordinateSchwartz K z₀ hR hRt F hF)

theorem nativeExteriorSpatialCoefficient_apply (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ F) (x : Spatial) :
    nativeExteriorSpatialCoefficient K z₀ hR hRt F hF x =
      nativeExteriorCoordinateCoefficient K z₀ hR hRt F (nativeSpatialToCoordinate x) := rfl

theorem nativeExteriorSpatialCoefficient_hasCompactSupport (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ F) :
    HasCompactSupport (nativeExteriorSpatialCoefficient K z₀ hR hRt F hF : Spatial → V) :=
  (nativeExteriorCoordinateCoefficient_hasCompactSupport K z₀ hR hRt F).comp_isClosedEmbedding
    nativeSpatialToCoordinate.toHomeomorph.isClosedEmbedding

theorem nativeExteriorSpatialCoefficient_germ (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (F : Complement K → V)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ F) (x : Spatial)
    (hx : nativeSpatialToCoordinate x ∈ nativeExteriorCoordinateSet K z₀ R) :
    (nativeExteriorSpatialCoefficient K z₀ hR hRt F hF : Spatial → V) =ᶠ[𝓝 x]
      (fun y => complementCoordinateExtension K z₀ F (nativeSpatialToCoordinate y)) :=
  (nativeExteriorCoordinateCoefficient_germ K z₀ hR hRt F (nativeSpatialToCoordinate x) hx).comp_tendsto
    nativeSpatialToCoordinate.continuous.continuousAt

end KnotHolonomy.Dots.Development.FixedConeBridge
