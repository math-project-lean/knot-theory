import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorCompactField

/-! Every original compact smooth native test gives a genuine compact Schwartz
test in the actual global coordinate chart. Its pointwise value and all three
coordinate derivatives are exact; this is used in reverse weak graph transport. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Genuine compact smooth coordinate zero extension of an original compact
core test, in the literal R3 chart carrier. -/
def nativeCompactCoordinateSchwartzR3 (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (u : compactSmoothCore K nu z₀) : 𝓢(R3,RealForm) :=
  (complementCoordinateExtension_hasCompactSupport K z₀ u.property).toSchwartzMap
    (complementCoordinateExtension_contDiff K z₀ u.property
      (nativeSmoothCoordinates_contMDiff K hnu z₀ u.val))

/-- The same actual compact test in the Euclidean Spatial carrier. -/
def nativeCompactCoordinateSchwartz (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (u : compactSmoothCore K nu z₀) : 𝓢(Spatial,RealForm) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ nativeSpatialToCoordinate
    (nativeCompactCoordinateSchwartzR3 K hnu z₀ u)

theorem nativeCompactCoordinateSchwartz_apply (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : compactSmoothCore K nu z₀) (p : Complement K) :
    nativeCompactCoordinateSchwartz K hnu z₀ u (nativeSpatialCoordinates K z₀ p) =
      fieldCoordinates K nu z₀ (smoothNativeField K u.val) p := by
  change complementCoordinateExtension K z₀ (fieldCoordinates K nu z₀ (smoothNativeField K u.val))
    (nativeSpatialToCoordinate (nativeSpatialCoordinates K z₀ p)) = _
  rw [nativeSpatialCoordinates,ContinuousLinearEquiv.apply_symm_apply,
    complementCoordinateExtension_apply]

theorem nativeCompactCoordinateSchwartz_hasCompactSupport (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : compactSmoothCore K nu z₀) :
    HasCompactSupport (nativeCompactCoordinateSchwartz K hnu z₀ u : Spatial → RealForm) :=
  (complementCoordinateExtension_hasCompactSupport K z₀ u.property).comp_isClosedEmbedding
    nativeSpatialToCoordinate.toHomeomorph.isClosedEmbedding

/-- Every original test derivative is the ordinary derivative of its genuine
compact coordinate Schwartz test, along the fixed Euclidean coordinate basis. -/
theorem nativeCompactCoordinateSchwartz_mvfderiv (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : compactSmoothCore K nu z₀)
    (p : Complement K) (j : Fin 3) :
    mvfderiv (𝓡 3) (fieldCoordinates K nu z₀ (smoothNativeField K u.val)) p
      (complementCoordinateFrame K z₀ p (Pi.single j 1)) =
      fderiv ℝ (nativeCompactCoordinateSchwartz K hnu z₀ u)
        (nativeSpatialCoordinates K z₀ p) (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  have he : fieldCoordinates K nu z₀ (smoothNativeField K u.val) =
      fun q => nativeCompactCoordinateSchwartz K hnu z₀ u (nativeSpatialCoordinates K z₀ q) :=
    funext (fun q => (nativeCompactCoordinateSchwartz_apply K hnu z₀ u q).symm)
  rw [he]
  exact nativeSpatialSchwartz_mvfderiv K z₀ (nativeCompactCoordinateSchwartz K hnu z₀ u) p j

/-- Literal original Hessian output of every original compact test in its
actual global coordinate Schwartz representative. -/
theorem nativeCompactCoordinateSchwartz_hessian (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : compactSmoothCore K nu z₀) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u.val)) p =
      (∑ j : Fin 3, nativeHessianCoordinatePrincipal K nu z₀ j p
        (fderiv ℝ (nativeCompactCoordinateSchwartz K hnu z₀ u)
          (nativeSpatialCoordinates K z₀ p) (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
      nativeHessianZerothCoefficient K hnu z₀ A hA hreg p
        (nativeCompactCoordinateSchwartz K hnu z₀ u (nativeSpatialCoordinates K z₀ p)) := by
  rw [nativeHessian_coordinate_expression]
  simp_rw [nativeCompactCoordinateSchwartz_mvfderiv K hnu z₀ u p]
  rw [nativeCompactCoordinateSchwartz_apply]

/-- Exact original L2 representative of each compact core test. -/
theorem nativeCompactCoordinateSchwartz_coreToH_ae (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (u : compactSmoothCore K nu z₀) :
    compactCoreToH K z₀ hnu u =ᵐ[patchedConeMeasure K nu]
      (fun p => nativeCompactCoordinateSchwartz K hnu.ne' z₀ u (nativeSpatialCoordinates K z₀ p)) := by
  have h := toH_ae K nu z₀ (smoothNativeField K u.val)
    (smoothNativeField_memL2 K hnu z₀ u.val u.property)
  exact h.trans (Eventually.of_forall (fun p =>
    (nativeCompactCoordinateSchwartz_apply K hnu.ne' z₀ u p).symm))

end KnotHolonomy.Dots.Development.FixedConeBridge
