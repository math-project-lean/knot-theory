import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactCoordinateTest
import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableTransposeCoefficients

/-! The real variable transpose coefficients are now obtained from the actual
original native principal and zeroth matrices. A genuine outer plateau makes
the full formal transpose equal to the original Hessian on its exterior. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The actual coordinate plateau in the Spatial carrier. It will be the outer
plateau, equal to one near every approximant's full support. -/
def nativeExteriorOperatorPlateau (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) : 𝓢(Spatial,ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ nativeSpatialToCoordinate
    (nativeExteriorCoordinateCutoff K z₀ hR hRt)

theorem nativeExteriorOperatorPlateau_germ (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K)
    (hp : p ∉ complementTubeBall K R) :
    (nativeExteriorOperatorPlateau K z₀ hR hRt : Spatial → ℝ) =ᶠ[𝓝 (nativeSpatialCoordinates K z₀ p)]
      (fun _ => 1) := by
  have hx : nativeSpatialToCoordinate (nativeSpatialCoordinates K z₀ p) ∈
      nativeExteriorCoordinateSet K z₀ R := by
    change complementCoordinates K z₀ p ∈ nativeExteriorCoordinateSet K z₀ R
    exact ⟨p,hp,rfl⟩
  exact (nativeExteriorCoordinateCutoff_one_germ K z₀ hR hRt _ hx).comp_tendsto
    nativeSpatialToCoordinate.continuous.continuousAt

/-- Genuine compact Schwartz extension of each actual native principal matrix. -/
def nativeExteriorPrincipalSchwartz (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (j : Fin 3) : 𝓢(Spatial,RealForm →L[ℝ] RealForm) :=
  nativeExteriorSpatialCoefficient K z₀ hR hRt (nativeHessianCoordinatePrincipal K nu z₀ j)
    (nativeHessianCoordinatePrincipal_contMDiff K hnu z₀ j)

theorem nativeExteriorPrincipalSchwartz_exterior (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p : Complement K) (hp : p ∉ complementTubeBall K R) (j : Fin 3) :
    nativeExteriorPrincipalSchwartz K hnu z₀ hR hRt j (nativeSpatialCoordinates K z₀ p) =
      nativeHessianCoordinatePrincipal K nu z₀ j p := by
  rw [nativeExteriorPrincipalSchwartz, nativeExteriorSpatialCoefficient_apply,
    nativeSpatialCoordinates, ContinuousLinearEquiv.apply_symm_apply,
    nativeExteriorCoordinateCoefficient_apply,
    (nativeExteriorPlateau_one_germ K z₀ hR hRt p hp).eq_of_nhds,one_smul]

/-- Genuine compact Schwartz extension of the original B(constant field)
zeroth matrix, with the original connection and regularity retained. -/
def nativeExteriorZerothSchwartz (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    𝓢(Spatial,RealForm →L[ℝ] RealForm) :=
  nativeExteriorSpatialCoefficient K z₀ hR hRt
    (nativeHessianZerothCoefficient K hnu z₀ A hA hreg)
    (nativeHessianZerothCoefficient_contMDiff K hnu z₀ A hA hreg)

theorem nativeExteriorZerothSchwartz_exterior (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p : Complement K) (hp : p ∉ complementTubeBall K R) :
    nativeExteriorZerothSchwartz K hnu z₀ hR hRt A hA hreg (nativeSpatialCoordinates K z₀ p) =
      nativeHessianZerothCoefficient K hnu z₀ A hA hreg p := by
  rw [nativeExteriorZerothSchwartz, nativeExteriorSpatialCoefficient_apply,
    nativeSpatialCoordinates, ContinuousLinearEquiv.apply_symm_apply,
    nativeExteriorCoordinateCoefficient_apply,
    (nativeExteriorPlateau_one_germ K z₀ hR hRt p hp).eq_of_nhds,one_smul]

def nativeExteriorTransposePrincipal (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    Fin 3 → 𝓢(Spatial,RealForm →L[ℝ] RealForm) :=
  realTransposePrincipalPerturbation (nativeExteriorOperatorPlateau K z₀ hR hRt)
    (nativeExteriorPrincipalSchwartz K hnu z₀ hR hRt)

def nativeExteriorTransposeZeroth (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    𝓢(Spatial,RealForm →L[ℝ] RealForm) :=
  realTransposeZeroth (nativeExteriorPrincipalSchwartz K hnu z₀ hR hRt)
    (nativeExteriorZerothSchwartz K hnu z₀ hR hRt A hA hreg)

/-- The actual variable formal transpose is exactly the original coordinate
Hessian expression throughout the genuine outer exterior. -/
theorem nativeExteriorTranspose_exterior (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (phi : 𝓢(Spatial,RealForm)) (p : Complement K) (hp : p ∉ complementTubeBall K R) :
    realVariableFormalTranspose (nativeExteriorTransposePrincipal K hnu z₀ hR hRt)
      (nativeExteriorTransposeZeroth K hnu z₀ hR hRt A hA hreg) phi
        (nativeSpatialCoordinates K z₀ p) =
      (∑ j : Fin 3, nativeHessianCoordinatePrincipal K nu z₀ j p
        (fderiv ℝ phi (nativeSpatialCoordinates K z₀ p) (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
      nativeHessianZerothCoefficient K hnu z₀ A hA hreg p (phi (nativeSpatialCoordinates K z₀ p)) := by
  unfold nativeExteriorTransposePrincipal nativeExteriorTransposeZeroth
  rw [realVariableFormalTranspose_eq_of_plateau _ _ _ _ _
    (nativeExteriorOperatorPlateau_germ K z₀ hR hRt p hp)]
  simp only [nativeExteriorPrincipalSchwartz_exterior K hnu z₀ hR hRt p hp,
    nativeExteriorZerothSchwartz_exterior K hnu z₀ hR hRt A hA hreg p hp]

/-- In particular, every original compact core test is acted on by exactly
its original B in this actual formal-transpose expression on the exterior. -/
theorem nativeExteriorTranspose_original_compact_test (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : compactSmoothCore K nu z₀) (p : Complement K) (hp : p ∉ complementTubeBall K R) :
    realVariableFormalTranspose (nativeExteriorTransposePrincipal K hnu z₀ hR hRt)
      (nativeExteriorTransposeZeroth K hnu z₀ hR hRt A hA hreg)
      (nativeCompactCoordinateSchwartz K hnu z₀ u) (nativeSpatialCoordinates K z₀ p) =
      fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu z₀ A hA hreg u.val)) p := by
  rw [nativeExteriorTranspose_exterior K hnu z₀ hR hRt A hA hreg _ p hp,
    nativeCompactCoordinateSchwartz_hessian K hnu z₀ A hA hreg u p]

end KnotHolonomy.Dots.Development.FixedConeBridge
