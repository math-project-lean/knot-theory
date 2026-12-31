import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorTranspose
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorNestedL2

/-! Actual compact native tests and locality of the literal variable output.
These are the pointwise suppliers for the two genuine weighted weak pairing
directions. No output support or new regularity hypothesis is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The literal first-order output vanishes away from the true closed support
of the smooth input. Its derivative vanishes there as a genuine germ. -/
theorem realVariableSchwartzExpression_zero_off_tsupport
    (a : Fin 3 → 𝓢(Spatial,RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial,RealForm →L[ℝ] RealForm)) (f : 𝓢(Spatial,RealForm))
    (x : Spatial) (hx : x ∉ tsupport f) :
    spatialRealPrincipal f x + ∑ j : Fin 3,
      a j x (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j)) + b x (f x) = 0 := by
  have hf : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hd : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hx
  simp only [spatialRealPrincipal,hd,hf,zero_apply,map_zero,
    Finset.sum_const_zero,add_zero]

/-- The actual chosen L2 representative of the variable output has the same
support property almost everywhere, proved from its literal expression. -/
theorem realVariableSchwartzOutput_zero_off_tsupport
    (a : Fin 3 → 𝓢(Spatial,RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial,RealForm →L[ℝ] RealForm)) (f : 𝓢(Spatial,RealForm)) :
    ∀ᵐ x : Spatial ∂volume, x ∉ tsupport f → realVariableSchwartzOutput a b f x = 0 := by
  filter_upwards [realVariableSchwartzOutput_ae a b f] with x hx hs
  exact hx.trans (realVariableSchwartzExpression_zero_off_tsupport a b f x hs)

/-- The actual original compact core carrier of the inner-cutoff Schwartz
test; its smoothness and compact support are already genuinely supplied. -/
def nativeExteriorCompactCore (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (phi : 𝓢(Spatial,RealForm)) : compactSmoothCore K nu z₀ :=
  ⟨nativeExteriorCompactField K hnu z₀ hR hRt phi,
    nativeExteriorCompactField_hasCompactSupport K hnu z₀ hR hRt phi⟩

/-- Exact actual physical coefficient representative of every original core
input, including the original compact Hessian applied to such an input. -/
theorem nativeCompactCoreToH_coefficients_ae (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (u : compactSmoothCore K nu z₀) :
    compactCoreToH K z₀ hnu u =ᵐ[patchedConeMeasure K nu]
      fieldCoordinates K nu z₀ (smoothNativeField K u.val) :=
  toH_ae K nu z₀ (smoothNativeField K u.val)
    (smoothNativeField_memL2 K hnu z₀ u.val u.property)

/-- The actual compact test has the exact cutoff pullback L2 representative. -/
theorem nativeExteriorCompactCore_value_ae (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (phi : 𝓢(Spatial,RealForm)) :
    compactCoreToH K z₀ hnu (nativeExteriorCompactCore K hnu.ne' z₀ hR hRt phi) =ᵐ[patchedConeMeasure K nu]
      (fun p => nativeExteriorPlateau K z₀ hR hRt p • phi (nativeSpatialCoordinates K z₀ p)) := by
  have h := nativeCompactCoreToH_coefficients_ae K hnu z₀
    (nativeExteriorCompactCore K hnu.ne' z₀ hR hRt phi)
  exact h.trans (Eventually.of_forall (fun p =>
    congrFun (nativeExteriorCompactField_coordinates K hnu.ne' z₀ hR hRt phi) p))

/-- On the actual original input exterior, the original Hessian of the inner
compact test equals the full formal transpose built using the outer plateau.
The cone, connection, and true native regularity are unchanged. -/
theorem nativeExteriorCompactCore_hessian_transpose (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrR : r ≤ R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (phi : 𝓢(Spatial,RealForm)) (p : Complement K) (hp : p ∉ complementTubeBall K R) :
    realVariableFormalTranspose (nativeExteriorTransposePrincipal K hnu.ne' z₀ hr (hrR.trans hRt))
      (nativeExteriorTransposeZeroth K hnu.ne' z₀ hr (hrR.trans hRt) A hA hreg) phi
      (nativeSpatialCoordinates K z₀ p) =
    fieldCoordinates K nu z₀ (smoothNativeField K
      (compactCoreHessian K z₀ hnu A hA hreg
        (nativeExteriorCompactCore K hnu.ne' z₀ hR hRt phi)).val) p := by
  have hpr : p ∉ complementTubeBall K r := fun h =>
    hp (nativeComplementTubeBall_mono K hrR hRt h)
  rw [nativeExteriorTranspose_exterior K hnu.ne' z₀ hr (hrR.trans hRt) A hA hreg phi p hpr]
  exact (nativeExteriorCompactField_hessian_exterior K hnu.ne' z₀ hR hRt A hA hreg phi p hp).symm

end KnotHolonomy.Dots.Development.FixedConeBridge
