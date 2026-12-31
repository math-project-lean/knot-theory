import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameDensity
import KnotHolonomy.Dots.Development.SphereIntegration.ConeOneFormPairing

/-! The actual intrinsic colored one-form pairing in the signed cone-unit tube frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The physical frame sum equals the tube-frame sum through the actual inverse metric. -/
theorem nativeConeOneFormInner_tubeFrame (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K)
    (a b : TangentSpace (𝓡 3) p →L[ℝ] V) :
    nativeConeOneFormInner K nu z₀ p a b = ∑ j : Fin 3,
      ⟪a (nativeTubeConeVectorField K nu j p), b (nativeTubeConeVectorField K nu j p)⟫_ℝ := by
  have ha (j : Fin 3) : a (nativeTubeConeVectorField K nu j p) = ∑ i : Fin 3,
      nativeTubeFrameCoordinates K nu z₀ p j i • a (complementCoordinateFrame K z₀ p (Pi.single i 1)) := by
    have h := congrArg a (nativeCoordinateFrame_expansion K z₀ p (nativeTubeConeVectorField K nu j p))
    simp only [map_sum, map_smul] at h
    exact h.symm
  rw [nativeConeOneFormInner_coordinate K hnu.ne']
  simp only [nativeConeRaisedCoordinate_tubeFrame K hnu z₀ hp hr, map_sum, map_smul,
    inner_sum, real_inner_smul_right, ha, sum_inner, real_inner_smul_left]
  exact Finset.sum_comm

/-- At the actual tube parameter, this is the same positive orthonormal frame used by B. -/
theorem nativeConeOneFormInner_nativeTubeParam (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K)
    (a b : TangentSpace (𝓡 3) (nativeTubeParam K x) →L[ℝ] V) :
    nativeConeOneFormInner K nu z₀ (nativeTubeParam K x) a b = ∑ j : Fin 3,
      ⟪a (nativeTubeConeFrame K nu x j), b (nativeTubeConeFrame K nu x j)⟫_ℝ := by
  rw [nativeConeOneFormInner_tubeFrame K hnu z₀ (nativeTubeParam_mem_puncturedTube K x)
    (by simpa only [tubeInverse_nativeTubeParam] using hx)]
  simp only [nativeTubeConeVectorField_param]

end KnotHolonomy.Dots.Development.SphereIntegration
